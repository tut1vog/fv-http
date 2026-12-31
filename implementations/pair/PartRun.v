(** * IV1314 (file PartRun): a connection on which not all is over, as an
      execution of the connection of HF

    [OneConn] has exchanges that are all over, one after another.  Here some
    requests [ql] were sent, the first [n] of them were taken, the responses
    [ll] to the first ones were begun, of the last of them only [v] is
    written, and the client has read the first [m] responses.  Any of this
    may stop where it is: a request that is not taken, a response that breaks
    off, one that nobody read.

    A response that is not all written still has a whole text in [ll]: one that
    it can be the beginning of.  That is no assumption about the server; the
    text is chosen when the execution is written down, and nothing of it but
    [v] is ever on the line.

    The events are in the order: all requests are sent; those that are taken
    are taken; the responses are written; the client reads.  This need not be
    the order in which it happened.  It is one in which nothing comes before
    what it needs.

    - [Partly]: what is asked of the texts;
    - [partly_run] (IV1314): then there is such an execution of
      [HFXRun.XRun]; [Told_part]: and what is on it.

    No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Mono Sound Prefix Response RRole HFOctets HFAssoc HFServerRead HFClientRead HFContext Server HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QARead TRBook TRHop TRMade1.
From IVDelta Require Import DeltaPath DeltaSerial.
From IVPair Require Import OneConn.
From FvHttp Require Import HFXOctets.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation reqs := (map (@fst request bytes)).

(** ** The texts *)
(** Each but the last request leaves the connection to its client. *)
Fixpoint Sent_ok (ql : list (request * bytes)) : Prop := match ql with
  | [] => True | (q, u) :: r => (exists cl, ReqOctets strict u q cl) /\ (r <> [] -> says_close (req_fields q) = false) /\ Sent_ok r end.
(** Each but the last that is taken persists. *)
Fixpoint Taken_ok (px : bool) (ql : list (request * bytes)) : Prop := match ql with
  | [] => True | (q, u) :: r => (exists cl, ReqOctets strict u q cl /\ (r <> [] -> cl = false /\ ReqPersists px q)) /\ Taken_ok px r end.
(** What is written: all of the responses, but of the last only [v]. *)
Fixpoint text_ (ll : list (list item)) (v : bytes) : bytes := match ll with [] => [] | [l] => v | l :: r => gtext l ++ text_ r v end.
Fixpoint Said_ok (qs : list request) (ll : list (list item)) (v : bytes) : Prop := match ll, qs with
  | [], _ => True | _, [] => False
  | l :: r, q :: qs => exists k, Group (req_method q) l k /\ match r with [] => exists w, gtext l = v ++ w | _ => k = CKeep /\ says_close (req_fields q) = false /\ Said_ok qs r v end end.
Definition items (ll : list (list item)) : list item := concat ll.
Record Partly (px : bool) (ql : list (request * bytes)) (n : nat) (ll : list (list item)) (v : bytes) (m : nat) : Prop := {
  pt_sent : Sent_ok ql;
  pt_taken : n <= len ql /\ Taken_ok px (firstn n ql);
  pt_said : len ll <= n /\ Said_ok (reqs ql) ll v;
  pt_read : m <= len (items ll) /\ len (gtext (firstn m (items ll))) <= len (text_ ll v) }.

Lemma text_pre ll v : forall qs, Said_ok qs ll v -> exists w, gtexts ll = text_ ll v ++ w.
Proof.
  induction ll as [|l ll IH]; intros qs H; [exists []; reflexivity|]. destruct qs as [|q qs]; [destruct H|]. destruct H as (k & _ & H). destruct ll as [|l' ll].
  - destruct H as (w & E). exists w. unfold gtexts. cbn. now rewrite app_nil_r.
  - destruct H as (_ & _ & H). destruct (IH _ H) as (w & E). exists w. unfold gtexts in *. cbn [map concat text_] in *. rewrite E. now rewrite app_assoc.
Qed.
Lemma gtext_app l m : gtext (l ++ m) = gtext l ++ gtext m. Proof. unfold gtext. now rewrite map_app, concat_app. Qed.
Lemma items_text ll : gtext (items ll) = gtexts ll.
Proof. induction ll as [|l ll IH]; [reflexivity|]. change (items (l :: ll)) with (l ++ items ll). change (gtexts (l :: ll)) with (gtext l ++ gtexts ll). now rewrite gtext_app, IH. Qed.

(** ** The requests are sent *)
Fixpoint ask_all (i a : nat) (ql : list (request * bytes)) : list xev := match ql with [] => [] | (q, u) :: r => XcStart i q u a :: XcWrite u :: ask_all (S i) (a + len u) r end.
Fixpoint mode_of (m : cmode) (ql : list (request * bytes)) : cmode := match ql with [] => m | (q, _) :: r => mode_of (if says_close (req_fields q) then MQuiet else MSend) r end.
Fixpoint take_all (i a : nat) (ql : list (request * bytes)) : list xev := match ql with [] => [] | (q, u) :: r =>
  let b := match r with [] => true | _ => false end in XsTake i (Took q) a (a + len u) (if b then Halted else Reading) b :: take_all (S i) (a + len u) r end.
Fixpoint say_all (i a : nat) (ll : list (list item)) (v : bytes) : list xev := match ll with
  | [] => [] | [l] => [XsAnswer i (gnews i a l) true; XsWrite v] | l :: r => XsAnswer i (gnews i a l) false :: XsWrite (gtext l) :: say_all (S i) (a + len (gtext l)) r v end.
Ltac opens := intros _ E; discriminate E.
Lemma begins_all (x : bytes) : Begins x x. Proof. exists []. symmetry. apply app_nil_r. Qed.

Section RUN.
Variables (c : ccfg) (d : scfg).
Hypotheses (Pc : c_persist c = true) (Pd : k_persist d = true) (Lv : k_lv d = Must).
Local Abbreviation Path := (Path c d).
Lemma ask_all_path s : s_out s = [] -> forall ql sent O m, Sent_ok ql -> (ql <> [] -> m = MSend) ->
  Path (mkCconn [] [] EOpen sent sent [] O [] m, s) (ask_all (len sent) (len O) ql) (mkCconn [] [] EOpen (sent ++ reqs ql) (sent ++ reqs ql) [] (O ++ qtext ql) [] (mode_of m ql), s).
Proof.
  intros So. induction ql as [|[q u] ql IH]; intros sent O m Ok Hm; [unfold qtext; cbn; rewrite !app_nil_r; constructor|]. destruct Ok as ((cl & U) & Cl & Ok). rewrite (Hm ltac:(discriminate)). cbn [ask_all].
  eapply PA_cons.
  { split; [|split; [reflexivity|cbn; eauto]]. unfold Occurs. cbn. rewrite So. split; [|split; [exists []; reflexivity|opens]]. repeat split; auto; [eauto|]. rewrite Pc. discriminate. }
  unfold xapply. cbn [kapply sapply fst snd c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode]. eapply PA_cons.
  { split; [|split; [reflexivity|cbn; exists []; symmetry; apply app_nil_r]]. unfold Occurs. cbn. rewrite So. split; [|split; [exists []; reflexivity|opens]]. split; [destruct (says_close _); [right|left]; reflexivity|exists []; symmetry; apply app_nil_r]. }
  unfold xapply. cbn [kapply sapply fst snd c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode]. rewrite skipn_all.
  specialize (IH (sent ++ [q]) (O ++ u) (if says_close (req_fields q) then MQuiet else MSend) Ok ltac:(intros Ne; now rewrite (Cl Ne))).
  rewrite !length_app in IH. cbn [List.length] in IH. rewrite Nat.add_1_r in IH. unfold qtext in *. cbn [map concat fst snd mode_of]. rewrite <- !app_assoc in IH. exact IH.
Qed.

(** ** Some of them are taken *)
Lemma take_all_path k Q : c_out k = Q -> forall tk P Z L, Q = P ++ qtext tk ++ Z -> Taken_ok (k_proxy d) tk ->
  Path (k, mkSconn Q (qtext tk ++ Z) EOpen L Reading false 0 [] [] [] WOpen []) (take_all (len L) (len P) tk)
    (k, mkSconn Q Z EOpen (L ++ map (fun x => Took (fst x)) tk) (match tk with [] => Reading | _ => Halted end) (match tk with [] => false | _ => true end) 0 [] [] [] WOpen []).
Proof.
  intros Ko. induction tk as [|[q u] tk IH]; intros P Z L EQ Ok; [unfold qtext; cbn; rewrite app_nil_r; constructor|]. destruct Ok as ((cl & U & Go) & Ok). cbn [take_all]. set (b := match tk with [] => true | _ => false end).
  assert (Eq : qtext ((q, u) :: tk) ++ Z = u ++ qtext tk ++ Z) by (unfold qtext; cbn; now rewrite <- app_assoc). rewrite Eq in *. eapply PA_cons.
  { split; [|split; [reflexivity|]].
    - unfold Occurs. cbn [server_ev SOccurs fst snd s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre sapply]. replace (len P + len u - len P) with (len u) by lia. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
      split; [split; [reflexivity|]; split|].
      + eapply R1_take; [exact (strict_take _ _ _ _ U)|]. destruct tk; [left; reflexivity|right]. destruct (Go ltac:(discriminate)). split; [reflexivity|]. split; assumption.
      + apply E_took; [|intros ->; reflexivity]. unfold b. destruct tk; [reflexivity|]. intros N. destruct (N (proj2 (Go ltac:(discriminate)))).
      + rewrite Ko. split; [apply begins_all|opens].
    - cbn. unfold spos. cbn. rewrite EQ, !length_app. repeat split; lia. }
  unfold xapply. cbn [kapply sapply fst snd s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre]. replace (len P + len u - len P) with (len u) by lia. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app]. destruct tk as [|x tk].
  - unfold b. unfold qtext. cbn. constructor.
  - specialize (IH (P ++ u) Z (L ++ [Took q]) ltac:(rewrite EQ, <- app_assoc; reflexivity) Ok). rewrite !length_app in IH. cbn [List.length] in IH. rewrite Nat.add_1_r in IH. rewrite <- app_assoc in IH. exact IH.
Qed.

(** ** The responses are written *)
Definition over_w (ll : list (list item)) : wmode := match ll with [] => WOpen | _ => WLast end.
Lemma say_step k Q Z L mo du n g O l q kk cl : c_out k = Q -> nth_error L n = Some (Took q) -> Group (req_method q) l kk -> (kk = CClose -> cl = true) -> (du = true -> S n = len L -> cl = true) ->
  XStep c d (k, mkSconn Q Z EOpen L mo du n g O [] WOpen []) (XsAnswer n (gnews n (len O) l) cl) (k, mkSconn Q Z EOpen L (if cl then Halted else mo) du (S n) (g ++ [map fst l]) O (gtext l) (if cl then WLast else WOpen) []).
Proof.
  intros Ko Nq G Ck Cd. pose proof (group_wrote _ (offers_upgrade q) _ _ G) as W. split; [|split].
  - unfold Occurs. cbn [server_ev SOccurs fst snd s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre map app pre_text concat sapply]. rewrite Ko.
    split; [|split; [apply begins_all|opens]].
    split; [reflexivity|]. split; [reflexivity|]. exists (Took q), kk. split; [exact Nq|]. rewrite gnews_rsp. unfold text_of. rewrite gnews_text. split; [exists false; exact W|].
    split; [exact (group_open _ _ _ G)|]. split; [exact Ck|]. split; [exact Cd|]. split; [unfold HFDuplex.Told; rewrite Lv; intros []|]. split; [unfold SaysAlways; rewrite Pd; discriminate|discriminate].
  - unfold xapply. cbn [kapply sapply fst snd s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre map app]. rewrite gnews_rsp. unfold text_of. rewrite gnews_text. reflexivity.
  - cbn [xfacts fst snd]. unfold Answers. cbn [s_left s_done s_pre s_out s_log List.length]. split; [reflexivity|]. split; [reflexivity|]. rewrite gnews_rsp, gnews_text. split; [reflexivity|]. exists (Took q). split; [exact Nq|]. exact (cut_all _ _ _ (group_pairs _ _ _ G)).
Qed.
Lemma write_step k Q Z L mo du n g O v w wm : c_out k = Q -> wm = WOpen \/ wm = WLast ->
  XStep c d (k, mkSconn Q Z EOpen L mo du n g O (v ++ w) wm []) (XsWrite v) (k, mkSconn Q Z EOpen L mo du n g (O ++ v) w wm []).
Proof.
  intros Ko Wm. split; [|split].
  - unfold Occurs. cbn. rewrite Ko. split; [split; [eauto|tauto]|split; [apply begins_all|opens]].
  - unfold xapply. cbn. now rewrite skipn_app, skipn_all, Nat.sub_diag.
  - cbn. eauto.
Qed.
Lemma say_all_path k Q Z L mo du : c_out k = Q -> forall ll qs D g O v, L = map Took (D ++ qs) -> Said_ok qs ll v -> len ll <= len qs ->
  exists g' mo' lf, Path (k, mkSconn Q Z EOpen L mo du (len D) g O [] WOpen []) (say_all (len D) (len O) ll v) (k, mkSconn Q Z EOpen L mo' du (len D + len ll) g' (O ++ text_ ll v) lf (over_w ll) []).
Proof.
  intros Ko. induction ll as [|l ll IH]; intros qs D g O v EL Ok Ln; [exists g, mo, []; cbn; rewrite app_nil_r, Nat.add_0_r; constructor|]. destruct qs as [|q qs]; [destruct Ok|]. destruct Ok as (kk & G & Ok).
  assert (Nq : nth_error L (len D) = Some (Took q)) by (rewrite EL, nth_error_map, nth_error_app2, Nat.sub_diag by lia; reflexivity). destruct ll as [|l' ll].
  - destruct Ok as (w & Ev). exists (g ++ [map fst l]), Halted, w. cbn [say_all text_ over_w List.length]. rewrite Nat.add_1_r. eapply PA_cons; [exact (say_step k Q Z L mo du _ g O l q kk true Ko Nq G ltac:(auto) ltac:(auto))|]. rewrite Ev.
    eapply PA_cons; [exact (write_step k Q Z L _ du _ _ O v w WLast Ko ltac:(auto))|constructor].
  - destruct Ok as (-> & _ & Ok). destruct (IH qs (D ++ [q]) (g ++ [map fst l]) (O ++ gtext l) v ltac:(rewrite EL, <- app_assoc; reflexivity) Ok ltac:(cbn in *; lia)) as (g' & mo' & lf & P). exists g', mo', lf.
    rewrite !length_app in P. cbn [List.length] in P. rewrite Nat.add_1_r in P. change (text_ (l :: l' :: ll) v) with (gtext l ++ text_ (l' :: ll) v). rewrite app_assoc. change (say_all (len D) (len O) (l :: l' :: ll) v) with (XsAnswer (len D) (gnews (len D) (len O) l) false :: XsWrite (gtext l) :: say_all (S (len D)) (len O + len (gtext l)) (l' :: ll) v).
    replace (len D + len (l :: l' :: ll)) with (S (len D) + len (l' :: ll)) by (cbn; lia). eapply PA_cons; [refine (say_step k Q Z L mo du _ g O l q CKeep false Ko Nq G ltac:(discriminate) _); intros _ E; exfalso; rewrite EL, length_map, length_app in E; cbn in *; lia|].
    eapply PA_cons; [|exact P]. pose proof (write_step k Q Z L mo du (S (len D)) (g ++ [map fst l]) O (gtext l) [] WOpen Ko ltac:(auto)) as Q0. rewrite app_nil_r in Q0. exact Q0.
Qed.

(** ** The client reads some *)
Definition then_mode (q : request) (k : Response.conn) (m : cmode) : cmode := match k with CKeep => after_final q m | CClose => MClosed | CTunnel => MSwitched end.
(** The server neither takes nor hears anything here. *)
Definition calm (e : xev) : bool := match e with XsAnswer _ _ _ | XsWrite _ | XsShut => true | e => negb (server_ev e) end.
(** Only the reading of responses, each once and as it was made. *)
Record Only_reads (gs : list rinst) (e : list xev) : Prop := {
  or_files : files_ e = map filed gs;
  or_still : Forall still_b e;
  or_calm : Forall (fun e => server_ev e = false) e;
  or_gives : gives_ e = []; or_begun : begun e = []; or_outs : outs ToClient e = []; or_in : ins ToClient e = []; or_shut : ~ In XsShut e }.
Lemma only_none : Only_reads [] []. Proof. split; try reflexivity; [constructor|constructor|intros []]. Qed.
Lemma only_cons g e gs es : files_ [e] = [filed g] -> still_b e -> server_ev e = false -> gives_ [e] = [] -> begun [e] = [] -> outs ToClient [e] = [] -> ins ToClient [e] = [] -> e <> XsShut -> Only_reads gs es -> Only_reads (g :: gs) (e :: es).
Proof.
  intros A B Cm C D E F N [A' B' Cm' C' D' E' F' N']. change (e :: es) with ([e] ++ es). split; unfold files_, gives_, begun, outs, ins in *; rewrite ?flat_map_app, ?A, ?C, ?D, ?E, ?F, ?A', ?C', ?D', ?E', ?F'; try reflexivity; [constructor; assumption|constructor; assumption|]. intros [I|I]; [exact (N I)|exact (N' I)].
Qed.
Lemma only_app gs es gs' es' : Only_reads gs es -> Only_reads gs' es' -> Only_reads (gs ++ gs') (es ++ es').
Proof.
  intros [A B Cm C D E F N] [A' B' Cm' C' D' E' F' N']. split; unfold files_, gives_, begun, outs, ins in *; rewrite ?flat_map_app, ?A, ?C, ?D, ?E, ?F, ?A', ?C', ?D', ?E', ?F', ?map_app; try reflexivity; [apply Forall_app; auto|apply Forall_app; auto|]. intros I. apply in_app_or in I. tauto.
Qed.
Section READS.
Variables (A O : bytes) (sent : list request) (s : sconn).
Hypothesis Bg : Begins A (s_out s).
Lemma read_group q l k qs i : Group (req_method q) l k -> i + S (len qs) = len sent -> forall p X got o z m0, p <= len l -> A = X ++ gtext (firstn p l) ++ z -> m0 = MSend \/ m0 = MQuiet ->
  exists es got', Path (mkCconn A (gtext (firstn p l) ++ z) EOpen sent (q :: qs) got O [] m0, s) es (mkCconn A z EOpen sent (if p =? len l then qs else q :: qs) got' O [] (if p =? len l then then_mode q k m0 else m0), s) /\
    Only_reads (firstn p (insts i o (len X) (map fst l) (map snd l))) es.
Proof.
  intros G Li. induction G as [r u k R I L T Tr|r u l k R I Sc Tr G IH]; intros p X got o z m0 Lp EA Hm; (destruct p as [|p]; [exists [], got; cbn; split; [constructor|exact only_none]|]).
  - cbn in Lp. assert (p = 0) as -> by lia. unfold gtext in *. cbn [firstn map concat fst snd insts List.length Nat.eqb] in *. rewrite app_nil_r in *. destruct (R false) as (Nu & _).
    exists [XcRead i r (len X) (len X + len u) true (then_mode q k m0)], (got ++ [(i, r)]). split.
    + eapply PA_cons; [|].
      { split; [|split; [reflexivity|]].
        - unfold Occurs. cbn [server_ev KOccurs fst snd c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode kapply]. split; [|split; [exact Bg|opens]].
          split; [exact Hm|]. exists q, qs, k. split; [reflexivity|]. replace (len X + len u - len X) with (len u) by lia. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
          split; [exact (strict_says _ _ _ _ _ _ _ R)|]. split; [symmetry; apply (final_interim q); [exact I|lia]|reflexivity].
        - cbn. unfold c_owner, kpos. cbn. rewrite EA, !length_app. split; [lia|]. split; [lia|]. split; [destruct u; [congruence|cbn; lia]|]. exists q, qs. split; [reflexivity|]. symmetry. apply final_interim; [exact I|lia]. }
      unfold xapply. cbn [kapply sapply fst snd c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode tl]. replace (len X + len u - len X) with (len u) by lia. rewrite skipn_app, skipn_all, Nat.sub_diag. constructor.
    + apply only_cons; try reflexivity; [|discriminate|exact only_none]. unfold filed, fin_of. cbn [ri_rsp ri_group ri_at ri_text]. rewrite (proj2 (Nat.leb_le _ _) L). unfold files_, stop. cbn [flat_map ev_files app ri_at ri_text]. do 2 f_equal. destruct k; [|reflexivity|congruence]. cbn. unfold after_final. destruct (says_close _); [reflexivity|]. destruct Hm as [-> | ->]; reflexivity.
  - pose proof (interim_range _ I) as Rg. destruct (R false) as (Nu & _). cbn [firstn List.length Nat.eqb map fst snd insts] in *. change (A = X ++ (u ++ gtext (firstn p l)) ++ z) in EA. match goal with |- context [gtext (?x :: firstn p l)] => change (gtext (x :: firstn p l)) with (u ++ gtext (firstn p l)) end. rewrite <- app_assoc in EA. rewrite <- app_assoc.
    destruct (IH p (X ++ u) (got ++ [(i, r)]) (S o) z m0 ltac:(lia) ltac:(rewrite EA, <- app_assoc; reflexivity) Hm) as (es & got' & P & On). exists (XcRead i r (len X) (len X + len u) false m0 :: es), got'. split.
    + eapply PA_cons; [|].
      { split; [|split; [reflexivity|]].
        - unfold Occurs. cbn [server_ev KOccurs fst snd c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode kapply]. split; [|split; [exact Bg|opens]].
          split; [exact Hm|]. exists q, qs, CKeep. split; [reflexivity|]. replace (len X + len u - len X) with (len u) by lia. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
          split; [exact (strict_says _ _ _ _ _ _ _ R)|]. split; [symmetry; exact (interim_not_final q _ I)|]. now rewrite Sc.
        - cbn. unfold c_owner, kpos. cbn. rewrite EA, !length_app. split; [lia|]. split; [lia|]. split; [destruct u; [congruence|cbn; lia]|]. exists q, qs. split; [reflexivity|]. symmetry. exact (interim_not_final q _ I). }
      unfold xapply. cbn [kapply sapply fst snd c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode tl]. replace (len X + len u - len X) with (len u) by lia. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app]. exact P.
    + rewrite length_app in On. apply only_cons; try reflexivity; [|discriminate|exact On]. unfold filed, fin_of. cbn [ri_rsp ri_group ri_at ri_text]. rewrite (proj2 (Nat.leb_gt _ _)) by lia. unfold files_, stop. cbn [flat_map ev_files app ri_at ri_text]. do 2 f_equal. destruct Hm as [-> | ->]; reflexivity.
Qed.
Lemma read_all : forall ll qs v m X got m0 y, Said_ok qs ll v -> len qs <= len sent -> m <= len (items ll) -> A = X ++ gtext (firstn m (items ll)) ++ y -> m0 = MSend \/ m0 = MQuiet ->
  exists es k', Path (mkCconn A (gtext (firstn m (items ll)) ++ y) EOpen sent qs got O [] m0, s) es (k', s) /\ (c_out k' = O /\ c_in k' = y /\ c_all k' = A) /\ Only_reads (firstn m (gins (len sent - len qs) (len X) ll)) es.
Proof.
  induction ll as [|l ll IH]; intros qs v m X got m0 y Ok Lq Lm EA Hm.
  - cbn in Lm. assert (m = 0) as -> by lia. eexists [], _. cbn. split; [constructor|split; [repeat split|exact only_none]].
  - destruct qs as [|q qs]; [destruct Ok|]. destruct Ok as (k & G & Ok). change (items (l :: ll)) with (l ++ items ll) in *. cbn [gins]. cbn [List.length] in Lq. set (i := len sent - len (q :: qs)).
    assert (Ei : i + S (len qs) = len sent) by (unfold i; cbn; lia). rewrite length_app in Lm. rewrite firstn_app, gtext_app, <- app_assoc in *. destruct (Nat.lt_ge_cases m (len l)) as [Lt|Ge].
    + replace (m - len l) with 0 in * by lia. cbn [firstn gtext map concat app] in *. destruct (read_group q l k qs i G Ei m X got 0 y m0 ltac:(lia) EA Hm) as (es & got' & P & On). exists es. eexists. split; [exact P|]. split; [repeat split|]. rewrite firstn_app, gnews_len. replace (m - len l) with 0 by lia. cbn [firstn]. rewrite app_nil_r. exact On.
    + destruct (read_group q l k qs i G Ei (len l) X got 0 (gtext (firstn (m - len l) (items ll)) ++ y) m0 (le_n _) ltac:(rewrite (firstn_all2 l) in EA by lia; now rewrite firstn_all) Hm) as (es & got' & P & On). rewrite Nat.eqb_refl, firstn_all in P. rewrite (firstn_all2 l) in * by lia.
      destruct (Nat.eq_dec (m - len l) 0) as [E0|E0].
      * rewrite E0 in *. exists es. eexists. split; [exact P|]. split; [repeat split|]. rewrite firstn_app, gnews_len, E0. cbn [firstn]. rewrite app_nil_r, firstn_all2 by (rewrite gnews_len; lia). rewrite firstn_all2 in On by (change (len (gnews i (len X) l) <= len l); rewrite gnews_len; lia). exact On.
      * destruct ll as [|l' ll]; [cbn in Lm; lia|]. destruct Ok as (-> & Sc & Ok). cbn [then_mode] in P. unfold after_final in P. rewrite Sc in P. destruct (IH qs v (m - len l) (X ++ gtext l) got' m0 y Ok ltac:(lia) ltac:(lia) ltac:(rewrite EA, <- app_assoc; reflexivity) Hm) as (es' & k' & P' & Co & On').
        exists (es ++ es'), k'. split; [exact (path_app _ _ _ _ _ _ _ P P')|]. split; [exact Co|]. rewrite firstn_app, gnews_len, firstn_all2 by (rewrite gnews_len; lia). rewrite firstn_all2 in On by (change (len (gnews i (len X) l) <= len l); rewrite gnews_len; lia). apply only_app; [exact On|].
        rewrite length_app in On'. replace (len sent - len qs) with (S i) in On' by lia. exact On'.
Qed.
End READS.

(** ** What is on it *)
Definition half_events (ql : list (request * bytes)) (n : nat) : list xev := ask_all 0 0 ql ++ XsArrive (qtext ql) :: take_all 0 0 (firstn n ql).
Record Told_part (ql : list (request * bytes)) (n : nat) (ll : list (list item)) (v : bytes) (m : nat) (sh : bool) (e1 e2 : list xev) : Prop := {
  tp_begun : begun (e1 ++ e2) = qins 0 0 ql;
  tp_outs : outs ToClient (e1 ++ e2) = text_ ll v;
  tp_in : ins ToClient (e1 ++ e2) = text_ ll v;
  tp_gives : gives_ (e1 ++ e2) = map given (gins 0 0 ll);
  tp_files : files_ (e1 ++ e2) = map filed (firstn m (gins 0 0 ll));
  tp_book : along (Good_book ql) book0 (e1 ++ e2) /\ Read_so ql n (book_of (e1 ++ e2));
  tp_shut : In XsShut (e1 ++ e2) <-> sh = true;
  (* the requests first, then the responses *)
  tp_first : begun e2 = [] /\ outs ToClient e1 = [] /\ Forall (fun e => forall w, e <> XsWrite w) e1;
  tp_form : e1 = half_events ql n /\ Forall (fun e => calm e = true) e2 /\ forall i gs cl, In (XsAnswer i gs cl) e2 -> exists l a, nth_error ll i = Some l /\ gs = gnews i a l /\ (S i = len ll -> cl = true) }.
Lemma calm_client e : server_ev e = false -> calm e = true. Proof. destruct e; intros H; try reflexivity; discriminate H. Qed.
Lemma say_answers v i0 gs cl : forall ll i a, In (XsAnswer i0 gs cl) (say_all i a ll v) -> exists l a0, i <= i0 /\ nth_error ll (i0 - i) = Some l /\ gs = gnews i0 a0 l /\ (S i0 = i + len ll -> cl = true).
Proof.
  induction ll as [|l ll IH]; intros i a H; [destruct H|]. destruct ll as [|l' ll].
  - destruct H as [H|[H|[]]]; [|discriminate H]. injection H as <- <- <-. exists l, a. rewrite Nat.sub_diag. auto.
  - destruct H as [H|[H|H]]; [|discriminate H|].
    + injection H as <- <- <-. exists l, a. rewrite Nat.sub_diag. repeat split; auto. cbn. lia.
    + destruct (IH _ _ H) as (l1 & a1 & Le & N & E & Q). exists l1, a1. replace (i0 - i) with (S (i0 - S i)) by lia. repeat split; auto; [lia|]. intros X. apply Q. cbn in *. lia.
Qed.
Lemma say_calm v : forall ll i a, Forall (fun e => calm e = true) (say_all i a ll v).
Proof. induction ll as [|l ll IH]; intros i a; [constructor|]. destruct ll as [|l' ll]; [repeat constructor|]. cbn [say_all]. constructor; [reflexivity|]. constructor; [reflexivity|apply IH]. Qed.
End RUN.

Lemma ask_shows ql : forall i a, begun (ask_all i a ql) = qins i a ql /\ outs ToClient (ask_all i a ql) = [] /\ ins ToClient (ask_all i a ql) = [] /\ gives_ (ask_all i a ql) = [] /\ files_ (ask_all i a ql) = [] /\ Forall still_b (ask_all i a ql) /\ ~ In XsShut (ask_all i a ql) /\ Forall (fun e => forall w, e <> XsWrite w) (ask_all i a ql).
Proof.
  induction ql as [|[q u] ql IH]; intros i a; cbn [ask_all qins]; [repeat split; try constructor; intros []|]. destruct (IH (S i) (a + len u)) as (A & B & C & D & E & F & G & H). unfold begun, outs, ins, gives_, files_ in *. cbn [flat_map ev_begun ev_gives ev_files put got app]. rewrite A. cbn.
  repeat split; auto; [repeat constructor; exact F|intros [Q|[Q|Q]]; [discriminate Q|discriminate Q|exact (G Q)]|constructor; [discriminate|constructor; [discriminate|exact H]]].
Qed.
Lemma take_shows tk : forall i a, begun (take_all i a tk) = [] /\ outs ToClient (take_all i a tk) = [] /\ ins ToClient (take_all i a tk) = [] /\ gives_ (take_all i a tk) = [] /\ files_ (take_all i a tk) = [] /\ ~ In XsShut (take_all i a tk) /\ Forall (fun e => forall w, e <> XsWrite w) (take_all i a tk).
Proof.
  induction tk as [|[q u] tk IH]; intros i a; cbn [take_all]; [repeat split; try constructor; intros []|]. destruct (IH (S i) (a + len u)) as (A & B & C & D & E & G & H). unfold begun, outs, ins, gives_, files_ in *. cbn. repeat split; auto; [intros [Q|Q]; [discriminate Q|exact (G Q)]|constructor; [discriminate|exact H]].
Qed.
Lemma say_shows v : forall ll qs i a, Said_ok qs ll v -> begun (say_all i a ll v) = [] /\ outs ToClient (say_all i a ll v) = text_ ll v /\ ins ToClient (say_all i a ll v) = [] /\ gives_ (say_all i a ll v) = map given (gins i a ll) /\ files_ (say_all i a ll v) = [] /\ ~ In XsShut (say_all i a ll v) /\ Forall still_b (say_all i a ll v).
Proof.
  induction ll as [|l ll IH]; intros qs i a Ok; [cbn; repeat split; try constructor; intros []|]. destruct qs as [|q qs]; [destruct Ok|]. destruct Ok as (k & G & Ok). pose proof (marks_group i a _ _ _ G) as Mk. destruct ll as [|l' ll].
  - cbn [say_all gins text_]. unfold begun, outs, ins, gives_, files_. cbn [flat_map ev_begun ev_gives ev_files put got app]. rewrite ?app_nil_r, Mk. cbn. rewrite ?app_nil_r. repeat split; [intros [Q|[Q|[]]]; discriminate Q|repeat constructor].
  - destruct Ok as (_ & _ & Ok). destruct (IH qs (S i) (a + len (gtext l)) Ok) as (A & B & C & D & E & F & H). change (say_all i a (l :: l' :: ll) v) with (XsAnswer i (gnews i a l) false :: XsWrite (gtext l) :: say_all (S i) (a + len (gtext l)) (l' :: ll) v). change (text_ (l :: l' :: ll) v) with (gtext l ++ text_ (l' :: ll) v). change (gins i a (l :: l' :: ll)) with (gnews i a l ++ gins (S i) (a + len (gtext l)) (l' :: ll)).
    set (es := say_all (S i) _ _ _) in *. unfold begun, outs, ins, gives_, files_ in *. cbn [flat_map ev_begun ev_gives ev_files put got app]. rewrite A, B, C, D, E, Mk, map_app. repeat split; [intros [Q|[Q|Q]]; [discriminate Q|discriminate Q|exact (F Q)]|repeat constructor; exact H].
Qed.
Lemma read_so_next (ql : list (request * bytes)) m b (q : request) (u : bytes) x a m0 b0 : nth_error ql m = Some (q, u) -> u <> [] -> a = len (qtext (firstn m ql)) -> Read_so ql m b -> Read_so ql (S m) (enter b (XsTake x (Took q) a (a + len u) m0 b0)).
Proof.
  intros N Ne -> R. assert (Lm : m < len ql) by (apply nth_error_Some; congruence). assert (Fs : firstn (S m) ql = firstn m ql ++ [(q, u)]) by (clear - N; revert ql N; induction m as [|m IH]; intros [|y ql] N; try discriminate N; [injection N as ->; reflexivity|cbn; f_equal; exact (IH _ N)]).
  assert (Lf : len (firstn m ql) = m) by (rewrite length_firstn; lia). destruct R as [A B C].
  assert (R' : Read_so (firstn m ql) (len (firstn m ql)) b) by (split; rewrite ?firstn_all; assumption). assert (R2 : Read_so (firstn (S m) ql) (len (firstn (S m) ql)) (enter b (XsTake x (Took q) (len (qtext (firstn m ql))) (len (qtext (firstn m ql)) + len u) m0 b0))) by (rewrite Fs; exact (take_so (firstn m ql) q u b x _ m0 b0 R' Ne eq_refl)). replace (len (firstn (S m) ql)) with (S m) in R2 by (rewrite length_firstn; lia). destruct R2 as [A' B' C']. rewrite firstn_firstn, Nat.min_id in A', B'. split; assumption.
Qed.
Lemma take_book (ql : list (request * bytes)) : forall (tk : list (request * bytes)) i m b, (exists r, skipn m ql = tk ++ r) -> Forall (fun x => snd x <> []) tk -> Read_so ql m b -> along (Good_book ql) b (take_all i (len (qtext (firstn m ql))) tk) /\ Read_so ql (m + len tk) (fold_left enter (take_all i (len (qtext (firstn m ql))) tk) b).
Proof.
  induction tk as [|[q u] tk IH]; intros i m b (r & E) Ne R.
  - cbn. rewrite Nat.add_0_r. split; [|exact R]. split; [|exact I]. destruct (Nat.le_gt_cases m (len ql)) as [L|L]; [exists m; auto|]. exists (len ql). split; [apply le_n|]. destruct R as [A B C]. rewrite firstn_all2 in A, B by lia. split; rewrite ?firstn_all; assumption.
  - assert (N : nth_error ql m = Some (q, u)) by (rewrite <- (Nat.add_0_r m), <- nth_error_skipn, E; reflexivity).
    assert (Lm : m < len ql) by (apply nth_error_Some; congruence). inversion Ne as [|? ? Nu Ne']; subst. cbn in Nu. cbn [take_all].
    assert (Fs : qtext (firstn (S m) ql) = qtext (firstn m ql) ++ u) by (unfold qtext; clear - N; revert ql N; induction m as [|m IH]; intros [|y ql] N; try discriminate N; [injection N as ->; cbn; now rewrite app_nil_r|cbn; rewrite <- app_assoc; f_equal; exact (IH _ N)]).
    pose proof (read_so_next ql m b q u i _ (if match tk with [] => true | _ => false end then Halted else Reading) (match tk with [] => true | _ => false end) N Nu eq_refl R) as X0.
    pose proof (IH (S i) (S m) _ ltac:(exists r; rewrite <- (skipn_skipn 1 m), E; reflexivity) Ne' X0) as Y. rewrite Fs, length_app in Y. replace (m + len ((q, u) :: tk)) with (S m + len tk) by (cbn; lia).
    split; [|exact (proj2 Y)]. split; [exists m; split; [lia|exact R]|exact (proj1 Y)].
Qed.
Lemma fold_still c : Forall still_b c -> forall ql m b, Read_so ql m b -> m <= len ql -> along (Good_book ql) b c /\ Read_so ql m (fold_left enter c b).
Proof. intros S ql m b R L. destruct (still_along ql m c S b R) as (A & B). split; [|exact B]. refine (along_imp _ _ _ _ _ A). intros b1 R1. exists m. auto. Qed.
Lemma sent_some px ql n : Taken_ok px (firstn n ql) -> Forall (fun x : request * bytes => snd x <> []) (firstn n ql).
Proof. generalize (firstn n ql) as tk. induction tk as [|[q u] tk IH]; [constructor|]. intros ((cl & U & _) & Ok). constructor; [|exact (IH Ok)]. cbn. intros ->. destruct U as (_ & U). exact (no_req_nil _ _ _ _ (U [])). Qed.
Lemma mode_there ql : forall m, m = MSend \/ m = MQuiet -> mode_of m ql = MSend \/ mode_of m ql = MQuiet.
Proof. induction ql as [|[q u] ql IH]; intros m H; [exact H|]. cbn. apply IH. destruct (says_close _); auto. Qed.
Lemma said_first (ql : list (request * bytes)) v : forall n ll, Said_ok (reqs ql) ll v -> len ll <= n -> Said_ok (reqs (firstn n ql)) ll v.
Proof.
  induction ql as [|[q u] ql IH]; intros n ll Sd Ll; [destruct ll; [destruct n; exact Logic.I|destruct Sd]|]. destruct ll as [|l ll]; [destruct n; exact Logic.I|]. destruct n as [|n]; [cbn in Ll; lia|]. destruct Sd as (k & G & Sd). exists k. split; [exact G|].
  destruct ll as [|l' ll]; [exact Sd|]. destruct Sd as (-> & Sc & Sd). split; [reflexivity|]. split; [exact Sc|]. apply IH; [exact Sd|cbn in *; lia].
Qed.
(** IV1314 *)
Theorem partly_run c d ql n ll v m sh : c_persist c = true -> k_persist d = true -> k_lv d = Must -> Partly (k_proxy d) ql n ll v m ->
  exists e1 e2 b, XRun c d (e1 ++ e2) b /\ Told_part ql n ll v m sh e1 e2 /\ c_all (fst b) = text_ ll v /\ kpos (fst b) = len (gtext (firstn m (items ll))).
Proof.
  intros Pc Pd Lv [Sn (Ln & Tk) (Ll & Sd) (Lm & Rd)]. set (Q := qtext ql). set (W := text_ ll v). set (tk := firstn n ql) in *. set (Z := qtext (skipn n ql)).
  assert (EQ : Q = [] ++ qtext tk ++ Z) by (unfold Q, Z, tk, qtext; cbn; now rewrite <- concat_app, <- map_app, firstn_skipn).
  assert (Lt : len tk = n) by (unfold tk; rewrite length_firstn; lia).
  pose proof (ask_all_path c d Pc sfresh eq_refl ql [] [] MSend Sn ltac:(auto)) as P1. cbn [app List.length] in P1. fold Q in P1. set (K1 := mkCconn _ _ _ _ _ _ _ _ _) in P1 at 2.
  assert (P2 : XStep c d (K1, sfresh) (XsArrive Q) (K1, mkSconn Q Q EOpen [] Reading false 0 [] [] [] WOpen [])).
  { split; [|split; [reflexivity|exact Logic.I]]. unfold Occurs. cbn. split; [split; [reflexivity|discriminate]|]. split; [apply begins_all|opens]. }
  pose proof (take_all_path c d K1 Q eq_refl tk [] Z [] EQ Tk) as P3. cbn [app List.length] in P3, EQ. rewrite <- EQ in P3.
  set (mo := match tk with [] => Reading | _ => Halted end) in P3. set (du := match tk with [] => false | _ => true end) in P3.
  assert (Sd' : Said_ok (reqs tk) ll v) by exact (said_first _ _ _ _ Sd Ll).
  destruct (say_all_path c d Pd Lv K1 Q Z (map (fun x => Took (fst x)) tk) mo du eq_refl ll (reqs tk) [] [] [] v ltac:(cbn; now rewrite map_map) Sd' ltac:(rewrite length_map; lia)) as (g' & mo' & lf & P4). cbn [app List.length Nat.add] in P4. fold W in P4. set (S4 := mkSconn _ _ _ _ _ _ _ _ _ _ (over_w ll) _) in P4.
  assert (Mk : mode_of MSend ql = MSend \/ mode_of MSend ql = MQuiet) by (apply mode_there; auto).
  set (K5 := mkCconn W W EOpen (reqs ql) (reqs ql) [] Q [] (mode_of MSend ql)).
  assert (P5 : XStep c d (K1, S4) (XcArrive W) (K5, S4)).
  { split; [|split; [reflexivity|exact Logic.I]]. unfold Occurs. cbn. split; [split; [reflexivity|destruct Mk as [-> | ->]; discriminate]|]. split; [apply begins_all|opens]. }
  assert (EW : exists y, W = [] ++ gtext (firstn m (items ll)) ++ y).
  { destruct (text_pre _ _ _ Sd) as (w & E). fold W in E. rewrite <- items_text, <- (firstn_skipn m (items ll)), gtext_app in E. exists (skipn (len (gtext (firstn m (items ll)))) W). cbn [app].
    rewrite <- (firstn_skipn (len (gtext (firstn m (items ll)))) W) at 1. f_equal. apply (f_equal (firstn (len (gtext (firstn m (items ll)))))) in E. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r in E. rewrite firstn_app in E. fold W in Rd. replace (len (gtext (firstn m (items ll))) - len W) with 0 in E by lia. rewrite firstn_O, app_nil_r in E. symmetry. exact E. }
  destruct EW as (y & EW). destruct (read_all c d W Q (reqs ql) S4 (begins_all _) ll (reqs ql) v m [] [] (mode_of MSend ql) y Sd (le_n _) Lm EW Mk) as (es & k6 & P6 & (Co & Ci & Ca) & On). cbn [app List.length] in P6, EW. rewrite <- EW in P6. rewrite Nat.sub_diag in On. cbn [List.length] in On.
  set (e1 := half_events ql n). set (e2 := say_all 0 0 ll v ++ XcArrive W :: es ++ if sh then [XsShut] else []).
  assert (P7 : exists b, Path c d (k6, S4) (if sh then [XsShut] else []) b /\ fst b = k6).
  { destruct sh; [|exists (k6, S4); split; [constructor|reflexivity]]. exists (xapply XsShut (k6, S4)). split; [|reflexivity]. eapply PA_cons; [|constructor]. split; [|split; [reflexivity|exact Logic.I]]. unfold Occurs. cbn. split; [destruct ll; discriminate|]. split; [|opens].
    cbn. rewrite Co. apply begins_all. }
  destruct P7 as (bz & P7 & Eb). exists e1, e2, bz.
  assert (P : Path c d jfresh (e1 ++ e2) bz).
  { unfold e1, e2, half_events. rewrite <- app_assoc. eapply path_app; [exact P1|]. cbn [app]. eapply PA_cons; [exact P2|]. eapply path_app; [exact P3|]. eapply path_app; [exact P4|]. eapply PA_cons; [exact P5|]. eapply path_app; [exact P6|exact P7]. }
  split; [exact (path_run c d _ _ _ P [] (XR_here _ _))|].
  destruct (ask_shows ql 0 0) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8). destruct (take_shows tk 0 0) as (B1 & B2 & B3 & B4 & B5 & B7 & B8). destruct (say_shows v ll (reqs ql) 0 0 Sd) as (C1 & C2 & C3 & C4 & C5 & C7 & C6). destruct On as [O1 O2 Oc O3 O4 O5 O6 O7].
  assert (Fl : forall T (f : xev -> list T), flat_map f (e1 ++ e2) = flat_map f (ask_all 0 0 ql) ++ f (XsArrive Q) ++ flat_map f (take_all 0 0 tk) ++ flat_map f (say_all 0 0 ll v) ++ f (XcArrive W) ++ flat_map f es ++ flat_map f (if sh then [XsShut] else [])).
  { intros T f. unfold e1, e2, half_events. rewrite !flat_map_app. cbn [flat_map]. rewrite !flat_map_app. now rewrite <- !app_assoc. }
  split; [|rewrite Eb; unfold kpos; rewrite Ca, Ci, EW; split; [reflexivity|rewrite length_app; lia]].
  constructor.
  - unfold begun in *. rewrite Fl, A1, B1, C1, O4. destruct sh; cbn; now rewrite app_nil_r.
  - unfold outs in *. rewrite Fl, A2, B2, C2, O5. destruct sh; cbn; now rewrite app_nil_r.
  - unfold ins in *. rewrite Fl, A3, B3, C3, O6. destruct sh; cbn; now rewrite app_nil_r.
  - unfold gives_ in *. rewrite Fl, A4, B4, C4, O3. destruct sh; cbn; now rewrite app_nil_r.
  - unfold files_ in *. rewrite Fl, A5, B5, C5, O1. destruct sh; cbn; now rewrite app_nil_r.
  - assert (R0 : Read_so ql 0 book0) by (split; reflexivity).
    destruct (fold_still (ask_all 0 0 ql ++ [XsArrive Q]) ltac:(apply Forall_app; split; [exact A6|repeat constructor]) ql 0 book0 R0 ltac:(lia)) as (D1 & D2).
    destruct (take_book ql tk 0 0 _ ltac:(exists (skipn n ql); cbn [skipn]; symmetry; apply firstn_skipn) (sent_some _ _ _ Tk) D2) as (D3 & D4). cbn [firstn qtext map concat List.length Nat.add] in D3, D4. unfold qtext in D3, D4. cbn [map concat List.length] in D3, D4. rewrite Lt in D4.
    destruct (fold_still e2 ltac:(unfold e2; apply Forall_app; split; [exact C6|]; constructor; [exact Logic.I|]; apply Forall_app; split; [exact O2|destruct sh; repeat constructor]) ql n _ D4 Ln) as (D5 & D6).
    assert (E1 : e1 = (ask_all 0 0 ql ++ [XsArrive Q]) ++ take_all 0 0 tk) by (unfold e1, half_events; rewrite <- app_assoc; reflexivity).
    split.
    + apply along_app; rewrite E1; [apply along_app; [exact D1|exact D3]|rewrite fold_left_app; exact D5].
    + unfold book_of. rewrite E1, !fold_left_app in *. exact D6.
  - unfold e1, e2, half_events. rewrite !in_app_iff. cbn [In]. rewrite !in_app_iff. cbn [In]. rewrite ?in_app_iff. split.
    + intros [[H|[H|H]]|[H|[H|[H|H]]]]; try discriminate H; try tauto. destruct sh; [reflexivity|destruct H].
    + intros ->. right. right. right. right. left. reflexivity.
  - split; [|split].
    + unfold e2, begun in *. rewrite flat_map_app. cbn [flat_map]. rewrite flat_map_app, C1, O4. destruct sh; reflexivity.
    + unfold e1, half_events, outs in *. rewrite flat_map_app. cbn [flat_map]. fold tk. now rewrite A2, B2.
    + unfold e1, half_events. apply Forall_app. split; [exact A8|]. constructor; [discriminate|exact B8].
  - split; [reflexivity|]. split.
    + unfold e2. apply Forall_app. split; [apply say_calm|]. constructor; [reflexivity|]. apply Forall_app. split; [exact (Forall_impl _ calm_client Oc)|destruct sh; repeat constructor].
    + intros i0 gs cl H. unfold e2 in H. apply in_app_or in H as [H|[H|H]]; [|discriminate H|].
      * destruct (say_answers _ _ _ _ _ _ _ H) as (l & a0 & _ & N & E & Qe). rewrite Nat.sub_0_r in N. exists l, a0. auto.
      * exfalso. apply in_app_or in H as [H|H]; [rewrite Forall_forall in Oc; discriminate (Oc _ H)|destruct sh; [destruct H as [H|[]]; discriminate H|destruct H]].
Qed.
