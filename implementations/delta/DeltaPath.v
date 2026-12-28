(** * IV-XI, IV934 to IV937 (file DeltaPath): one exchange on a connection
      at rest

    [Path c d b l b']: the events [l] lead from [b] to [b'] by
    [HFXRun.XStep].  Two paths are built here, for any texts that the
    strict grammar gives:

    - [ask_path]: the client writes a request, it comes in, and the server
      takes it;
    - [reply_path]: the server answers with a group ([Group]: 1xx
      responses and a final one), writes it, it comes in, and the client
      reads each of them.

    From rest to rest, or, where the last response or the request ends the
    connection, to an end.  No rule of HF-X is replaced: each step is an
    [XStep].  No implementation is mentioned. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Mono Sound Prefix Response RRole HFOctets HFAssoc HFServerRead HFClientRead HFContext Server HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy.
Import ListNotations.

Set Default Goal Selector "!".

Section Path.
Variables (c : ccfg) (d : scfg).
Inductive Path (b : cconn * sconn) : list xev -> cconn * sconn -> Prop :=
| PA_nil : Path b [] b
| PA_cons e b1 l b2 : XStep c d b e b1 -> Path b1 l b2 -> Path b (e :: l) b2.
Lemma path_app b l b1 m b2 : Path b l b1 -> Path b1 m b2 -> Path b (l ++ m) b2.
Proof. induction 1 as [|b e b1 l b3 S _ IH]; [auto|]. intros H. cbn. exact (PA_cons _ _ _ _ _ S (IH H)). Qed.
Lemma path_one b e b1 : XStep c d b e b1 -> Path b [e] b1.
Proof. intros S. exact (PA_cons _ _ _ _ _ S (PA_nil _)). Qed.
End Path.

(** ** The texts *)
Definition item := (response * bytes)%type.
(** The responses to one request, for its method: how the last one leaves
    the connection. *)
Inductive Group (m : bytes) : list item -> conn -> Prop :=
| Gr_last r u k : RspOctets rstrict m u r k -> interim (rsp_status r) = false -> 200 <= rsp_status r -> k <> CTunnel -> rsp_trailers r = [] -> Group m [(r, u)] k
| Gr_mid r u l k : RspOctets rstrict m u r CKeep -> interim (rsp_status r) = true -> says_close (rsp_fields r) = false -> rsp_trailers r = [] -> Group m l k -> Group m ((r, u) :: l) k.
Definition gtext (l : list item) : bytes := concat (map snd l).
Definition gnews (i a : nat) (l : list item) : list rinst := insts i 0 a (map fst l) (map snd l).

Lemma interim_range st : interim st = true -> 100 <= st < 200 /\ st <> 101.
Proof. unfold interim. rewrite !andb_true_iff, negb_true_iff, Nat.leb_le, Nat.ltb_lt, Nat.eqb_neq. tauto. Qed.
Lemma group_wrote m up l k : Group m l k -> Wrote m up (map fst l) (gtext l) false k.
Proof.
  unfold gtext. induction 1 as [r u k R I L _ _|r u l k R I S _ _ IH]; cbn [map concat fst snd].
  - rewrite app_nil_r. apply W_final; [exact R|exact I|lia].
  - exact (W_interim _ _ _ _ _ _ _ _ _ R I S IH).
Qed.
Lemma group_open m l k : Group m l k -> k <> CTunnel.
Proof. induction 1; assumption. Qed.
Lemma group_len m l k : Group m l k -> l <> [].
Proof. destruct 1; discriminate. Qed.
Lemma group_calm m l k : Group m l k -> Forall (fun x : item => rsp_trailers (fst x) = [] /\ 100 <= rsp_status (fst x) /\ rsp_status (fst x) <> 101) l.
Proof. induction 1 as [r u k _ _ L _ T|r u l k _ I _ T _ IH]; constructor; cbn [fst]; auto; [split; [exact T|lia]|]. apply interim_range in I. tauto. Qed.
Lemma group_framed m l k x : Group m l k -> In x l -> exists k0, RspOctets rstrict m (snd x) (fst x) k0.
Proof. induction 1 as [r u k R _ _ _ _|r u l k R _ _ _ _ IH]; (intros [<-|I]; [eauto|]); [destruct I|exact (IH I)]. Qed.
Lemma group_one_final m l k : Group m l k -> exists l0 r u, l = l0 ++ [(r, u)] /\ Forall (fun x : item => rsp_status (fst x) < 200) l0 /\ 200 <= rsp_status r.
Proof.
  induction 1 as [r u k _ _ L _ _|r u l k _ I _ _ _ (l0 & r0 & u0 & -> & F & L)]; [exists [], r, u; auto|]. exists ((r, u) :: l0), r0, u0. split; [reflexivity|]. split; [|exact L].
  constructor; [cbn [fst]; apply interim_range in I; lia|exact F].
Qed.

Lemma group_pairs m l k : Group m l k -> Forall2 (fun r u => exists k, RspOctets rstrict m u r k) (map fst l) (map snd l).
Proof. induction 1; cbn; constructor; eauto. Qed.

(** ** A connection at rest
    The server has [O], the client has [A]; so many requests, with these
    responses. *)
Section Rest.
Variables (A O : bytes) (sent : list request) (got : list (nat * response)) (said : list (list response)).
Definition restK := mkCconn A [] EOpen sent [] got O [] MSend.
Definition restS := mkSconn O [] EOpen (map Took sent) Reading false (length sent) said A [] WOpen [].
(** With a request taken and not answered; [b]: it is the last. *)
Definition askedK (q : request) (u : bytes) := mkCconn A [] EOpen (sent ++ [q]) [q] got (O ++ u) [] (if says_close (req_fields q) then MQuiet else MSend).
Definition askedS (q : request) (u : bytes) (b : bool) := mkSconn (O ++ u) [] EOpen (map Took (sent ++ [q])) (if b then Halted else Reading) b (length sent) said A [] WOpen [].
End Rest.

Section Exchange.
Variables (c : ccfg) (d : scfg).
Hypotheses (Pc : c_persist c = true) (Pd : k_persist d = true) (Lv : k_lv d = Must).
Local Notation Path := (Path c d).

Definition ask_ev (i a : nat) (q : request) (u : bytes) (b : bool) : list xev :=
  [XcWrite u; XsArrive u; XsTake i (Took q) a (a + length u) (if b then Halted else Reading) b].

Lemma strict_take u q cl z : ReqOctets strict u q cl -> Req lenient_req (u ++ z) q z cl.
Proof. intros (_ & H). exact (Req_mono _ _ (profile_le_strict _) _ _ _ _ (H z)). Qed.

Lemma start_step A O sent got said q u cl : ReqOctets strict u q cl ->
  XStep c d (restK A O sent got, restS A O sent said) (XcStart (length sent) q u (length O))
    (mkCconn A [] EOpen (sent ++ [q]) [q] got O u (if says_close (req_fields q) then MQuiet else MSend), restS A O sent said).
Proof.
  intros U. split; [|split; [reflexivity|]].
  - unfold Occurs. cbn. split; [|split; [exists []; symmetry; apply app_nil_r|intros _ E; discriminate E]].
    repeat split; auto; [eauto|]. rewrite Pc. discriminate.
  - cbn. eauto.
Qed.
Lemma ask_path A O sent got said q u cl b : ReqOctets strict u q cl -> (b = false -> cl = false /\ ReqPersists (k_proxy d) q) ->
  Path (mkCconn A [] EOpen (sent ++ [q]) [q] got O u (if says_close (req_fields q) then MQuiet else MSend), restS A O sent said) (ask_ev (length sent) (length O) q u b)
    (askedK A O sent got q u, askedS A O sent said q u b).
Proof.
  intros U Go. unfold ask_ev. eapply PA_cons.
  { split; [|split; [reflexivity|]].
    - unfold Occurs. cbn. split; [split; [destruct (says_close _); [right|left]; reflexivity|exists []; symmetry; apply app_nil_r]|]. split; [exists []; symmetry; apply app_nil_r|intros _ E; discriminate E].
    - cbn. exists []. symmetry. apply app_nil_r. }
  unfold xapply. cbn [kapply sapply fst snd c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode]. rewrite skipn_all. eapply PA_cons.
  { split; [|split; [reflexivity|exact I]]. unfold Occurs. cbn. split; [split; [reflexivity|discriminate]|]. split; [exists []; symmetry; apply app_nil_r|intros _ E; discriminate E]. }
  unfold xapply. cbn [kapply sapply fst snd restS s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre app]. eapply PA_cons; [|].
  { split; [|split; [reflexivity|]].
    - unfold Occurs. cbn [server_ev SOccurs fst snd s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre]. replace (length O + length u - length O) with (length u) by lia. rewrite skipn_all.
      split; [split; [reflexivity|]; split; [|]|].
      + eapply R1_take; [rewrite <- (app_nil_r u); exact (strict_take _ _ _ _ U)|]. destruct b; [left; reflexivity|right]. destruct (Go eq_refl). split; [reflexivity|]. split; assumption.
      + apply E_took; [|intros ->; reflexivity]. destruct b; [reflexivity|]. intros N. destruct (N (proj2 (Go eq_refl))).
      + split; [exists []; symmetry; apply app_nil_r|intros _ E; discriminate E].
    - cbn. rewrite length_map. unfold spos. cbn. rewrite length_app. repeat split; lia. }
  replace (xapply _ _) with (askedK A O sent got q u, askedS A O sent said q u b); [apply PA_nil|].
  unfold xapply, askedK, askedS. cbn [kapply sapply fst snd s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre]. replace (length O + length u - length O) with (length u) by lia. rewrite skipn_all, map_app. reflexivity.
Qed.

(** *** The answer *)
Fixpoint read_ev (i a : nat) (l : list item) (m0 m1 : cmode) : list xev :=
  match l with
  | [] => []
  | (r, u) :: l => let fin := 200 <=? rsp_status r in XcRead i r a (a + length u) fin (if fin then m1 else m0) :: read_ev i (a + length u) l m0 m1
  end.
Definition after (q : request) (k : conn) : cmode :=
  match k with CKeep => after_final q (if says_close (req_fields q) then MQuiet else MSend) | CClose => MClosed | CTunnel => MSwitched end.
Lemma strict_says ro e m u r k z : RspOctets rstrict m u r k -> ClientSays ro e m (u ++ z) (CRead r z k).
Proof. intros U. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U (finished e)) z)). Qed.
Lemma reads_path A0 (sent : list request) q O s l k : Group (req_method q) l k -> forall X (got : list (nat * response)), A0 = X ++ gtext l -> Begins A0 (s_out s) ->
  let m0 := if says_close (req_fields q) then MQuiet else MSend in
  Path (mkCconn A0 (gtext l) EOpen (sent ++ [q]) [q] got O [] m0, s) (read_ev (length sent) (length X) l m0 (after q k))
    (mkCconn A0 [] EOpen (sent ++ [q]) [] (got ++ map (fun x : item => (length sent, fst x)) l) O [] (after q k), s).
Proof.
  clear Pc Pd Lv. intros G. induction G as [r u k R I L T Tr|r u l k R I S Tr _ IH]; intros X got EA Bg m0; cbn [read_ev map fst].
  - rewrite (proj2 (Nat.leb_le _ _) L). unfold gtext. cbn [map concat snd]. rewrite app_nil_r. unfold gtext in EA. cbn [map concat snd] in EA. rewrite app_nil_r in EA. destruct (R false) as (Nu & _).
    eapply PA_cons; [|].
    { split; [|split; [reflexivity|]].
      - unfold Occurs. cbn [server_ev KOccurs fst snd c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode kapply]. split; [|split; [exact Bg|intros _ E; discriminate E]].
        split; [unfold m0; destruct (says_close (req_fields q)); [right|left]; reflexivity|]. exists q, [], k. split; [reflexivity|]. replace (length X + length u - length X) with (length u) by lia. rewrite skipn_all.
        split; [rewrite <- (app_nil_r u) at 1; exact (strict_says _ _ _ _ _ _ _ R)|]. split; [symmetry; apply (final_interim q); [exact I|lia]|]. unfold after. destruct k; reflexivity.
      - cbn. unfold c_owner, kpos. cbn. rewrite EA, !length_app. cbn. split; [lia|]. split; [lia|]. split; [destruct u; [congruence|cbn; lia]|]. exists q, []. split; [reflexivity|]. symmetry. apply final_interim; [exact I|lia]. }
    unfold xapply. cbn [kapply sapply fst snd c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode tl]. replace (length X + length u - length X) with (length u) by lia. rewrite skipn_all. apply PA_nil.
  - pose proof (interim_range _ I) as Rg. rewrite (proj2 (Nat.leb_gt _ _)) by lia. destruct (R false) as (Nu & _).
    assert (Eg : gtext ((r, u) :: l) = u ++ gtext l) by reflexivity. rewrite Eg in *.
    eapply PA_cons; [|].
    { split; [|split; [reflexivity|]].
      - unfold Occurs. cbn [server_ev KOccurs fst snd c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode kapply]. split; [|split; [exact Bg|intros _ E; discriminate E]].
        split; [unfold m0; destruct (says_close (req_fields q)); [right|left]; reflexivity|]. exists q, [], CKeep. split; [reflexivity|]. replace (length X + length u - length X) with (length u) by lia. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
        split; [exact (strict_says _ _ _ _ _ _ _ R)|]. split; [symmetry; exact (interim_not_final q _ I)|]. rewrite S. reflexivity.
      - cbn. unfold c_owner, kpos. cbn. rewrite EA, !length_app. cbn. split; [lia|]. split; [lia|]. split; [destruct u; [congruence|cbn; lia]|]. exists q, []. split; [reflexivity|]. symmetry. exact (interim_not_final q _ I). }
    unfold xapply. cbn [kapply sapply fst snd c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode tl]. replace (length X + length u - length X) with (length u) by lia. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
    replace (length X + length u) with (length (X ++ u)) by apply length_app. replace (got ++ (length sent, r) :: map _ l) with ((got ++ [(length sent, r)]) ++ map (fun x : item => (length sent, fst x)) l) by (rewrite <- app_assoc; reflexivity).
    apply IH; [rewrite EA, <- app_assoc; reflexivity|exact Bg].
Qed.

Definition answer_ev (n a : nat) (l : list item) (cl : bool) : xev := XsAnswer n (gnews n a l) cl.
Definition doneK (A O : bytes) (sent : list request) (got : list (nat * response)) (q : request) (u : bytes) (l : list item) (k : conn) : cconn :=
  mkCconn (A ++ gtext l) [] EOpen (sent ++ [q]) [] (got ++ map (fun x : item => (length sent, fst x)) l) (O ++ u) [] (after q k).
Definition saidS (A O : bytes) (sent : list request) (said : list (list response)) (q : request) (u : bytes) (l : list item) (b cl : bool) : sconn :=
  mkSconn (O ++ u) [] EOpen (map Took (sent ++ [q])) (if cl then Halted else if b then Halted else Reading) b (S (length sent)) (said ++ [map fst l]) A (gtext l) (if cl then WLast else WOpen) [].
Definition doneS (A O : bytes) (sent : list request) (said : list (list response)) (q : request) (u : bytes) (l : list item) (b cl : bool) : sconn :=
  mkSconn (O ++ u) [] EOpen (map Took (sent ++ [q])) (if cl then Halted else if b then Halted else Reading) b (S (length sent)) (said ++ [map fst l]) (A ++ gtext l) [] (if cl then WLast else WOpen) [].
Lemma gnews_rsp n a l : news (gnews n a l) = map fst l.
Proof. apply insts_rsp. rewrite !length_map. reflexivity. Qed.
Lemma gnews_text n a l : map ri_text (gnews n a l) = map snd l.
Proof. apply insts_text. rewrite !length_map. reflexivity. Qed.
Lemma answer_step A O sent got said q u b l k cl : Group (req_method q) l k -> (k = CClose -> cl = true) -> (b = true -> cl = true) ->
  XStep c d (askedK A O sent got q u, askedS A O sent said q u b) (answer_ev (length sent) (length A) l cl) (askedK A O sent got q u, saidS A O sent said q u l b cl).
Proof.
  intros G Ck Cb. pose proof (group_wrote _ (offers_upgrade q) _ _ G) as W. unfold answer_ev.
  assert (Nq : nth_error (map Took (sent ++ [q])) (length sent) = Some (Took q)) by (rewrite map_app, nth_error_app2, length_map, Nat.sub_diag by (rewrite length_map; lia); reflexivity).
  split; [|split].
  - unfold Occurs. cbn [server_ev SOccurs fst snd askedS s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre map app pre_text concat].
    split; [|split; [exists []; symmetry; apply app_nil_r|intros _ E; discriminate E]].
    split; [reflexivity|]. split; [reflexivity|]. exists (Took q), k. split; [exact Nq|]. rewrite gnews_rsp. unfold text_of. rewrite gnews_text. split; [exists false; exact W|].
    split; [exact (group_open _ _ _ G)|]. split; [exact Ck|]. split; [auto|]. split; [unfold Told; rewrite Lv; intros []|]. split; [unfold SaysAlways; rewrite Pd; discriminate|discriminate].
  - unfold xapply, saidS, askedS. cbn [kapply sapply fst snd askedK s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre map app]. rewrite gnews_rsp. unfold text_of. rewrite gnews_text. reflexivity.
  - cbn [xfacts fst snd]. unfold Answers. cbn [askedS s_left s_done s_pre s_out s_log length]. split; [reflexivity|]. split; [reflexivity|]. rewrite gnews_rsp, gnews_text. split; [reflexivity|]. exists (Took q). split; [exact Nq|]. exact (cut_all _ _ _ (group_pairs _ _ _ G)).
Qed.
Lemma reply_path A O sent got said q u b l k cl : Group (req_method q) l k ->
  let m0 := if says_close (req_fields q) then MQuiet else MSend in
  Path (askedK A O sent got q u, saidS A O sent said q u l b cl) (XsWrite (gtext l) :: XcArrive (gtext l) :: read_ev (length sent) (length A) l m0 (after q k))
    (doneK A O sent got q u l k, doneS A O sent said q u l b cl).
Proof.
  intros G m0. eapply PA_cons.
  { split; [|split; [reflexivity|]].
    - unfold Occurs. cbn. split; [|split; [exists []; symmetry; apply app_nil_r|intros _ E; discriminate E]]. split; [exists []; symmetry; apply app_nil_r|]. destruct cl; auto.
    - cbn. exists []. symmetry. apply app_nil_r. }
  unfold xapply. cbn [kapply sapply fst snd saidS s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre]. rewrite skipn_all. eapply PA_cons.
  { split; [|split; [reflexivity|exact I]]. unfold Occurs. cbn. split; [split; [reflexivity|destruct (says_close _); discriminate]|]. split; [exists []; symmetry; apply app_nil_r|intros _ E; discriminate E]. }
  unfold xapply. cbn [kapply sapply fst snd askedK c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode app].
  exact (reads_path (A ++ gtext l) sent q (O ++ u) (doneS A O sent said q u l b cl) l k G A got eq_refl ltac:(exists []; symmetry; apply app_nil_r)).
Qed.
(** Where nothing ends the connection, it is at rest again. *)
Lemma done_rest A O sent got said q u l : says_close (req_fields q) = false ->
  doneK A O sent got q u l CKeep = restK (A ++ gtext l) (O ++ u) (sent ++ [q]) (got ++ map (fun x : item => (length sent, fst x)) l) /\
  doneS A O sent said q u l false false = restS (A ++ gtext l) (O ++ u) (sent ++ [q]) (said ++ [map fst l]).
Proof. intros S. unfold doneK, restK, doneS, restS, after, after_final. rewrite S, length_app, Nat.add_1_r. auto. Qed.
End Exchange.
