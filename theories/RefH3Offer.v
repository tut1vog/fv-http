(** What may come to one of the two HTTP/3 programs when the other one may
    also refuse requests, take them back, and send a GOAWAY.

    [offered] is wider than the family [supplied] of [RefH3Support].  The
    messages on the request streams are the same, but any request stream
    may be reset, or no longer be read, at any time, the control stream of
    the server may end in one GOAWAY, and a decoder stream may tell of
    streams given up.  Besides, the user or the operator may act whenever
    they like.  [offered_lives]: nothing of this makes a program give up
    the connection. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFH3ControlWire HFH3Control HFH3Message HFH3Frames
  HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackInput HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support.
From FvHttp Require RefH2App Server HFGoaway.
Import ListNotations String.StringSyntax.

(** ** The unidirectional streams *)
(** The GOAWAY, if there is one, and the streams given up. *)
Definition notice3 cut := match cut with Some n => put_frame 7 (vint62 n) | None => [] end.
Definition cancels ids := flat_map (fun i => write_feedback (Cancel i)) ids.
Definition cut_ok server (cut : option nat) := forall n, cut = Some n -> server = true /\ n mod 4 = 0 /\ in_range n.
(** What the peer of [server] may write on stream [id] besides messages. *)
Definition opening3 server id y := (id = my_control (negb server) /\ exists cut, cut_ok (negb server) cut /\ y = my_hello ++ notice3 cut) \/
  (id = my_decoder (negb server) /\ exists ids, y = vint 3 ++ cancels ids).
Lemma opening_uni server id y : opening3 server id y -> identifiers (side3 (negb server)) Uni id.
Proof. intros [[-> _]|[-> _]]; destruct server; split; vm_compute; reflexivity. Qed.
Lemma opening_typed server id y h k r : opening3 server id y -> starts h y -> RefH3Door.typed h k r ->
  (k = Control /\ id = my_control (negb server) /\ exists cut, cut_ok (negb server) cut /\ starts r (settings_frame ++ notice3 cut)) \/
  (k = HFH3Control.Decoder /\ id = my_decoder (negb server) /\ exists ids, starts r (cancels ids)).
Proof.
  intros G (z & E) T. destruct G as [[-> (cut & C & ->)]|[-> (ids & ->)]].
  - destruct (typed_split 0 _ (settings_frame ++ notice3 cut) k r ltac:(unfold vlimit; lia) (eq_sym (app_assoc _ _ _)) _ eq_refl _ _ (eq_sym E) T) as [-> F]. left. split; [reflexivity|]. split; [reflexivity|]. exists cut. split; [exact C|]. exists z. now symmetry.
  - destruct (typed_split 3 _ (cancels ids) k r ltac:(unfold vlimit; lia) eq_refl _ eq_refl _ _ (eq_sym E) T) as [-> F]. right. split; [reflexivity|]. split; [reflexivity|]. exists ids,z. now symmetry.
Qed.
Lemma goaway_whole n : in_range n -> read_one Open (notice3 (Some n)) = Next (FGoaway n) [].
Proof.
  intros R. cbn [notice3]. rewrite <- (app_nil_r (put_frame 7 (vint62 n))). apply goaway62_back. unfold in_range in R. unfold top. apply Nat2Z.inj_lt. rewrite Nat2Z.inj_mul, Nat2Z.inj_pow.
  change (Z.of_nat 64 * Z.of_nat 256 ^ Z.of_nat 7)%Z with (2 ^ 62)%Z. exact R.
Qed.
Lemma goaway_taken p n out : n mod 4 = 0 -> transition (plain (opposite (side3 true))) (Active p None None) (FGoaway n) out -> out = Live (Active p (Some n) None).
Proof. intros M T. unfold transition in T. cbn [receiver plain] in T. unfold goaway_update, HFGoaway.receive, HFGoaway.kind_ok, HFGoaway.decreasing, goaway_side in T. rewrite M in T. exact T. Qed.
(** How far such a control stream can have been read. *)
Lemma opening_drunk server cut x z st y : cut_ok server cut -> x ++ z = settings_frame ++ notice3 cut -> drunk (opposite (side3 server)) NeedSettings x st y ->
  (st = NeedSettings /\ y = x) \/ (exists p, st = Active p None None /\ y ++ z = notice3 cut) \/ exists p n, cut = Some n /\ st = Active p (Some n) None /\ y = [] /\ z = [].
Proof.
  intros C E D. induction D as [|st1 y f w st2 _ IH R T U]; [now left|]. right. destruct IH as [[-> ->]|[(p & -> & Y)|(p & n & _ & _ & -> & _)]]; [| |destruct (read_nothing _ _ R)].
  - left. pose proof (read_more _ _ _ z R) as R'. rewrite E in R'. rewrite (proj1 (settings_back AtServer _) : read_one Open (settings_frame ++ notice3 cut) = _) in R'. injection R' as <- Y. apply first_is_settings in T as (? & p & _ & _ & ->). eauto.
  - right. destruct cut as [n|]; [|apply app_eq_nil in Y as [-> _]; destruct (read_nothing _ _ R)]. destruct (C _ eq_refl) as (-> & M & Rg). pose proof (read_more _ _ _ z R) as R'. rewrite Y, (goaway_whole _ Rg) in R'. injection R' as <- W. symmetry in W. apply app_eq_nil in W as [-> ->].
    exists p,n. split; [reflexivity|]. split; [|auto]. apply (goaway_taken _ _ _ M) in T. now injection T as ->.
Qed.
Lemma good_frame x z f y : read_one Open (x ++ z) = Next f y -> read_one Open x <> FrameError.
Proof.
  intros W R. unfold read_one in R, W. destruct (envelope x) as [[q u]|] eqn:En; [|discriminate]. destruct (decode q) eqn:Dq; [discriminate|]. rewrite (HFInterimSeries.suffix3 _ _ _ z En), Dq in W. discriminate.
Qed.
Lemma opening_unrefused server cut x st y r : cut_ok server cut -> starts x (settings_frame ++ notice3 cut) -> drunk (opposite (side3 server)) NeedSettings x st y -> ~ refused_frame (opposite (side3 server)) st y r.
Proof.
  intros C (z & E) D. symmetry in E. pose proof (proj1 (settings_back AtServer (notice3 cut)) : read_one Open (settings_frame ++ notice3 cut) = _) as W.
  destruct (opening_drunk _ _ _ _ _ _ C E D) as [[-> ->]|[(p & -> & Y)|(p & n & _ & _ & -> & _)]].
  - intros [[R _]|(f & w & R & T)]; [rewrite <- E in W; exact (good_frame _ _ _ _ W R)|]. pose proof (read_more _ _ _ z R) as R'. rewrite E, W in R'. injection R' as <- _.
    cbn [transition] in T. destruct T as [(p & _ & T)|[B _]]; [discriminate|]. destruct B as [B|(p & _ & B)]; [|apply B; exact I].
    inversion B as [i v I P|N|]; subst.
    + destruct I as [I|[I|[]]]; injection I as <- <-; cbn in P; intuition discriminate.
    + apply N. repeat constructor; cbn; intuition discriminate.
  - destruct cut as [n|]; [|apply app_eq_nil in Y as [-> _]; intros [[R _]|(f & w & R & _)]; discriminate]. destruct (C _ eq_refl) as (-> & M & Rg). pose proof (goaway_whole _ Rg) as G. rewrite <- Y in G.
    intros [[R _]|(f & w & R & T)]; [exact (good_frame _ _ _ _ G R)|]. pose proof (read_more _ _ _ z R) as R'. rewrite G in R'. injection R' as <- _.
    apply (goaway_taken _ _ _ M) in T. discriminate.
  - intros [[R _]|(f & w & R & _)]; discriminate.
Qed.
Lemma cancels_read ids x f y : starts x (cancels ids) -> read_feedback HFHpackWire.unlimited x = Some (f,y) -> exists i ids', f = Cancel i /\ ids = i :: ids' /\ starts y (cancels ids').
Proof.
  intros (z & E) R. pose proof (HFQpackInput.feedback_stable _ _ _ _ R z) as R'. rewrite <- E in R'. destruct ids as [|i ids]; [discriminate|]. cbn [cancels flat_map] in R'. rewrite feedback_roundtrip in R'. injection R' as <- W.
  exists i,ids. split; [reflexivity|]. split; [reflexivity|]. exists z. exact W.
Qed.
Lemma cancels_heeded x y : heeded x y -> forall ids, starts x (cancels ids) -> exists ids', starts y (cancels ids').
Proof. induction 1 as [|y i z _ IH R]; intros ids S; [eauto|]. destruct (IH _ S) as (ids1 & S1). destruct (cancels_read _ _ _ _ S1 R) as (? & ids2 & _ & _ & S2). eauto. Qed.

(** ** The family *)
Definition comes server msgs h (d : ref3_delivery) :=
  (exists ps, script msgs (r3_sid d) = Some ps /\ starts h (written ps) /\ (r3_fin d = true -> h = written ps)) \/
  (exists y, opening3 server (r3_sid d) y /\ starts h y /\ r3_fin d = false).
Inductive offered server msgs : list event3 -> Prop :=
| OF_none : offered server msgs []
| OF_idle es e : offered server msgs es -> idle3 e -> offered server msgs (es ++ [e])
| OF_begin es : offered server msgs es -> Forall idle3 es -> offered server msgs (es ++ [H3Begin alpn_h3])
| OF_came es d : offered server msgs es -> In (H3Begin alpn_h3) es -> comes server msgs (heard (es ++ [H3Came d]) (r3_sid d)) d -> offered server msgs (es ++ [H3Came d])
| OF_reset es id code : offered server msgs es -> In (H3Begin alpn_h3) es -> script msgs id <> None -> offered server msgs (es ++ [H3Reset id code])
| OF_stopped es id code : offered server msgs es -> In (H3Begin alpn_h3) es -> script msgs id <> None -> offered server msgs (es ++ [H3Stopped id code]).
Lemma offered_snoc server msgs es e : offered server msgs (es ++ [e]) -> offered server msgs es /\ (idle3 e \/ (e = H3Begin alpn_h3 /\ Forall idle3 es) \/ (In (H3Begin alpn_h3) es /\
  ((exists d, e = H3Came d /\ comes server msgs (heard (es ++ [e]) (r3_sid d)) d) \/ (exists id code, e = H3Reset id code /\ script msgs id <> None) \/ exists id code, e = H3Stopped id code /\ script msgs id <> None))).
Proof.
  intros H. inversion H as [E|es0 e0 A B E|es0 A B E|es0 d A B C E|es0 id code A B C E|es0 id code A B C E]; [now destruct es|..]; apply app_inj_tail in E as [-> <-]; (split; [exact A|]); auto; right; right; (split; [exact B|]); eauto 8.
Qed.
Lemma offered_front server msgs a b : offered server msgs (a ++ b) -> offered server msgs a.
Proof. induction b as [|e b IH] using rev_ind; [now rewrite app_nil_r|]. rewrite app_assoc. intros H. exact (IH (proj1 (offered_snoc _ _ _ _ H))). Qed.
Theorem offered_heard server msgs es : offered server msgs es -> forall id, heard es id = [] \/ (exists ps, script msgs id = Some ps /\ starts (heard es id) (written ps)) \/ exists y, opening3 server id y /\ starts (heard es id) y.
Proof.
  induction 1 as [|es e _ IH I|es _ IH _|es d _ IH _ A|es j code _ IH _ _|es j code _ IH _ _]; intros id; [now left|..].
  1: destruct I as [->|(j & ->)]. 1,2,3,5,6: rewrite heard_snoc, app_nil_r; apply IH. destruct (Nat.eq_dec (r3_sid d) id) as [<-|N]; [|rewrite (heard_other _ _ _ N); apply IH]. right.
  destruct A as [(ps & A & B & _)|(y & A & B & _)]; eauto.
Qed.
Theorem offered_ends server msgs es : offered server msgs es -> forall d, In (H3Came d) es -> r3_fin d = true -> identifiers AtClient Bidi (r3_sid d) ->
  exists ps, script msgs (r3_sid d) = Some ps /\ heard es (r3_sid d) = written ps.
Proof.
  assert (Skip : forall es e, (forall id, heard1 id e = []) -> (forall d, e <> H3Came d) -> (forall d, In (H3Came d) es -> r3_fin d = true -> identifiers AtClient Bidi (r3_sid d) -> exists ps, script msgs (r3_sid d) = Some ps /\ heard es (r3_sid d) = written ps) ->
    forall d, In (H3Came d) (es ++ [e]) -> r3_fin d = true -> identifiers AtClient Bidi (r3_sid d) -> exists ps, script msgs (r3_sid d) = Some ps /\ heard (es ++ [e]) (r3_sid d) = written ps).
  { intros es0 e H N IH d I. rewrite heard_snoc, H, app_nil_r. apply in_app_or in I as [I|[I|[]]]; [now apply IH|destruct (N _ I)]. }
  induction 1 as [|es e _ IH I|es _ IH _|es e S IH _ A|es j code _ IH _ _|es j code _ IH _ _]; intros d; [intros []|..].
  1: destruct I as [->|(j & ->)]. 1,2,3,5,6: apply Skip; [reflexivity|discriminate|exact IH].
  intros I F Nu. apply in_app_or in I as [I|[I|[]]].
  - destruct (IH _ I F Nu) as (ps & P & H). exists ps. split; [exact P|]. destruct (Nat.eq_dec (r3_sid e) (r3_sid d)) as [E|N]; [|now rewrite (heard_other _ _ _ N)].
    destruct A as [(ps' & A & (z & B) & _)|(y & A & _)]; [|destruct (uni_request _ _ (opening_uni _ _ _ A)); now rewrite E]. rewrite E in A, B. assert (ps' = ps) as -> by congruence.
    rewrite heard_snoc, H in *. rewrite <- (app_nil_r (written ps)) in B at 1. rewrite <- app_assoc in B. apply app_inv_head in B. symmetry in B. apply app_eq_nil in B as [-> _]. now rewrite app_nil_r.
  - injection I as ->. destruct A as [(ps & A & _ & B)|(y & A & _)]; [eauto|]. destruct (uni_request _ _ (opening_uni _ _ _ A) Nu).
Qed.
Lemma offered_typed server msgs es : offered server msgs es -> forall j k r, identifiers (side3 (negb server)) Uni j -> RefH3Door.typed (heard es j) k r ->
  (k = Control /\ j = my_control (negb server) /\ exists cut, cut_ok (negb server) cut /\ starts r (settings_frame ++ notice3 cut)) \/ (k = HFH3Control.Decoder /\ j = my_decoder (negb server) /\ exists ids, starts r (cancels ids)).
Proof.
  intros S j k r Nj T. destruct (offered_heard _ _ _ S j) as [E|[(ps & P & _)|(y & G & Sy)]]; [rewrite E in T; discriminate|destruct (uni_request _ _ Nj (proj1 (script_request _ _ _ P)))|exact (opening_typed _ _ _ _ _ _ G Sy T)].
Qed.
Lemma other_side server : side3 server = opposite (side3 (negb server)). Proof. now destruct server. Qed.
Theorem offered_uni server msgs es who dr id b (over : Prop) : offered server msgs es -> (forall j k, In (j,k) (d_kinds dr) -> identifiers (side3 (negb server)) Uni j /\ exists r, RefH3Door.typed (heard es j) k r) ->
  who = side3 server -> ~ over -> identifiers (side3 (negb server)) Uni id -> ~ faulted who (d_kinds dr) id (heard es id) over b.
Proof.
  intros S Ks -> Ov Nu. pose proof (offered_typed _ _ _ S) as Ty.
  assert (Go : forall r, ~ (exists rest st y, RefH3Door.typed (heard es id) Control rest /\ drunk (side3 server) NeedSettings rest st y /\ refused_frame (side3 server) st y r)).
  { intros r (rest & st & y & T & D & F). rewrite other_side in D, F. destruct (Ty _ _ _ Nu T) as [(_ & _ & cut & C & X)|(X & _)]; [exact (opening_unrefused _ _ _ _ _ _ C X D F)|discriminate]. }
  destruct b as [r]. destruct r; cbn [faulted]; try apply Go.
  - intros (k & r & T & N & R). inversion R as [|A]; subst. apply A. pose proof (Ty _ _ _ Nu T) as X. destruct X as [(-> & E & _)|(-> & E & _)];
      intros _ O; apply in_map_iff in O as ((j & q) & Q & I); cbn [snd] in Q; subst q; destruct (Ks _ _ I) as (Nj & r' & T');
      destruct (Ty _ _ _ Nj T') as [(X & E' & _)|(X & E' & _)]; try discriminate; apply N; rewrite E, <- E'; exact (in_map fst _ _ I).
  - intros [O _]. exact (Ov O).
  - intros [(r & T)|X]; [|exact (Go _ X)]. destruct (Ty _ _ _ Nu T) as [(X & _)|(X & _)]; discriminate.
Qed.

(** ** No reason to give up *)
Lemma idle_waits c0 t c : opened3 c0 -> runs3 c0 t c -> Forall idle3 (events3 t) -> c = c0.
Proof.
  intros Op. induction 1 as [|t c e _ IH]; [reflexivity|]. rewrite events3_snoc. intros F. apply Forall_app in F as [F1 F2]. rewrite (IH F1). inversion F2 as [|? ? I _]; subst. unfold conn3_did. rewrite (proj1 (opened_fresh _ Op)). destruct I as [->|(j & ->)]; reflexivity.
Qed.
Theorem offered_lives c0 t c msgs e w : opened3 c0 -> script_ok c0 msgs = true -> runs3 c0 t c -> alive c0 t c -> offered (c_server c0) msgs (events3 t ++ [e]) -> ~ stopped c e w.
Proof.
  intros Op Ok R A S St. pose proof (stops_grounded _ _ _ _ _ Op A St) as G. destruct (opened_way _ _ _ Op A) as (Sv & _ & Jb).
  pose proof (alive_tidy _ _ _ Op R) as Tid.
  pose proof (offered_snoc _ _ _ _ S) as [S0 Le].
  assert (Dr : doored (me c) (heard (events3 t)) (c_door c)).
  { destruct A as [[W ->]|(So & _)]; [|exact (co_door _ _ _ (proj1 (so_core _ _ _ So)))].
    assert (D0 : c_door c0 = shut_door) by (destruct Op as [(name & ->)|(name & jobs & E)]; [reflexivity|]; unfold conn3_client in E; destruct (_ && _); [now injection E as <-|discriminate]).
    rewrite D0. constructor; cbn; try (now intros ? ? []); [constructor| |auto]. intros id _ _. rewrite (waiting_quiet _ _ W). split; [reflexivity|]. discriminate. }
  assert (Mo : opposite (me c) = side3 (negb (c_server c0))) by (unfold me; rewrite Sv; now destruct (c_server c0)).
  assert (Ks : forall j k, In (j,k) (d_kinds (c_door c)) -> identifiers (side3 (negb (c_server c0))) Uni j /\ exists r, RefH3Door.typed (heard (events3 t ++ [e]) j) k r).
  { intros j k I. rewrite <- Mo. split; [exact (dr_numbers _ _ _ Dr _ _ I)|]. destruct (dr_typed _ _ _ Dr _ _ I) as (r & T & _). rewrite heard_snoc. eexists. exact (typed_more _ _ _ _ T). }
  assert (Fine : forall id ps, script msgs id = Some ps -> forallb part_ok ps = true).
  { intros id ps P. destruct (script_request _ _ _ P) as (_ & Nt & _). unfold script_ok in Ok. destruct (c_server c0) eqn:Sv0; [rewrite forallb_forall in Ok; exact (proj1 (ask_scan _ (Ok _ (nth_error_In _ _ Nt))))|].
    destruct (script_reply c0 msgs _ _ ltac:(unfold script_ok; now rewrite Sv0) Sv0 Nt) as (q & _ & F). exact (proj1 (reply_scan _ _ F)). }
  assert (Tys : forall id k r, RefH3Door.typed (heard (events3 t ++ [e]) id) k r -> k <> HFH3Control.Encoder /\ (k = HFH3Control.Decoder -> exists ids, starts r (cancels ids))).
  { intros id k r T. destruct (offered_heard _ _ _ S id) as [E|[(ps & P & (z & Sp))|(y & Gr & Sy)]]; [rewrite E in T; discriminate| |].
    - destruct ps as [|p ps]; [symmetry in Sp; apply app_eq_nil in Sp as [E _]; rewrite E in T; discriminate|]. destruct (script_request _ _ _ P) as (Nu & Nt & _).
      cbn [written flat_map] in Sp. unfold put_part in Sp.
      assert (Hd : exists ty q, ty < vlimit /\ ty <> 2 /\ ty <> 3 /\ written (p :: ps) = vint ty ++ q).
      { pose proof (Fine _ _ P) as O. cbn [forallb] in O. apply andb_true_iff in O as [O _]. cbn [written flat_map]. destruct p as [fs|b|ty pl]; cbn [put_part]; unfold put_frame; rewrite <- !app_assoc.
        - exists 1. eexists. split; [unfold vlimit; lia|]. do 2 (split; [discriminate|]). reflexivity.
        - exists 0. eexists. split; [unfold vlimit; lia|]. do 2 (split; [discriminate|]). reflexivity.
        - exists ty. eexists. cbn [part_ok] in O. rewrite !andb_true_iff, Nat.ltb_lt in O. destruct O as [[O _] D]. split; [exact O|]. split; [intros ->; discriminate|]. split; [|reflexivity].
          intros ->. unfold decode, singleton in D. cbn [tag HFH3ControlWire.payload] in D. destruct (take_integer pl) as [[? [|]]|]; discriminate. }
      destruct Hd as (ty & q & Lt & N2 & N3 & Hd). change (written (p :: ps) = heard (events3 t ++ [e]) id ++ z) in Sp. rewrite Hd in Sp.
      destruct (typed_split ty _ q k r Lt eq_refl _ eq_refl _ _ (eq_sym Sp) T) as [-> _]. destruct ty as [|[|[|[|ty]]]]; try lia; split; discriminate.
    - destruct (opening_typed _ _ _ _ _ _ Gr Sy T) as [(-> & _)|(-> & _ & X)]; split; try discriminate; auto. }
  assert (Clear : forall j, identifiers AtClient Bidi j -> clear_part (events3 t ++ [e]) (part_then (events3 t ++ [e]) c e) j).
  { intros j Nu. pose proof (proj2 (request_right j) Nu) as Rq. destruct (script msgs j) as [ps|] eqn:P.
    - destruct (script_request _ _ _ P) as (_ & Nt & Ej).
      assert (Hs : starts (heard (events3 t ++ [e]) j) (written ps)).
      { destruct (offered_heard _ _ _ S j) as [E|[(ps' & P' & X)|(y & Gr & _)]]; [exists (written ps); now rewrite E|congruence|destruct (uni_request _ _ (opening_uni _ _ _ Gr) Nu)]. }
      destruct Hs as (z & Z). exists ps,z.
      split; [exact (Fine _ _ P)|]. split; [now symmetry|]. intros x fin dir [Pf Pd]. split.
      + intros F. destruct (Pf F) as [(l & L & Sn & Fi & _)|(Hx & d & -> & Ed & Fi)].
        * destruct (proj1 Tid _ _ L Fi) as (es1 & d & es2 & Ev & Ed & Fd & Hd). rewrite <- Sn, <- Hd. rewrite Ev in S0. change (H3Came d :: es2) with ([H3Came d] ++ es2) in S0. rewrite app_assoc in S0. apply offered_front in S0. rewrite <- Ed in Nu |- *.
          destruct (offered_ends _ _ _ S0 d (in_or_app _ _ _ (or_intror (in_eq _ _))) Fd Nu) as (ps' & P' & ->). congruence.
        * rewrite <- Hx, <- Ed. rewrite <- Ed in Nu. destruct (offered_ends _ _ _ S d (in_or_app _ _ _ (or_intror (in_eq _ _))) Fi Nu) as (ps' & P' & ->). congruence.
      + unfold script_ok in Ok. destruct (c_server c0) eqn:Sv0.
        * assert (dir = Request) as ->.
          { destruct Pd as [(x' & fin' & l & L & _ & _ & <- & _)|[_ ->]]; [|reflexivity]. destruct A as [[_ ->]|(So & _)]; [destruct (opened_fresh _ Op) as (_ & M0 & _); rewrite M0 in L; discriminate|]. pose proof (proj2 (so_core _ _ _ So)) as Sd. unfold side in Sd. rewrite Sv in Sd. exact (proj1 (se_lanes _ Sd _ _ L)). }
          rewrite forallb_forall in Ok. exact (proj2 (ask_scan _ (Ok _ (nth_error_In _ _ Nt)))).
        * destruct Pd as [(x' & fin' & l & L & _ & _ & <- & _)|[X _]]; [|congruence]. destruct A as [[_ ->]|(So & _)]; [destruct (opened_fresh _ Op) as (_ & M0 & _); rewrite M0 in L; discriminate|]. pose proof (proj2 (so_core _ _ _ So)) as Sd. unfold side in Sd. rewrite Sv in Sd.
          destruct (script_reply c0 msgs _ _ ltac:(unfold script_ok; now rewrite Sv0) Sv0 Nt) as (q & Nq & F). rewrite <- Jb in Nq. assert (Lq : j / 4 < count c) by (unfold count; apply nth_error_Some; congruence).
          destruct (as_jobs _ _ _ Sd _ _ Lq Nq) as (l' & _ & L' & D & _). rewrite <- Ej in L'. assert (l' = l) as -> by congruence. rewrite D. exact (proj2 (reply_scan _ _ F)).
    - exists [],[]. assert (E : heard (events3 t ++ [e]) j = []) by (destruct (offered_heard _ _ _ S j) as [E|[(ps' & P' & _)|(y & Gr & _)]]; [exact E|congruence|destruct (uni_request _ _ (opening_uni _ _ _ Gr) Nu)]).
      split; [reflexivity|]. split; [now rewrite E|]. intros x fin dir [Pf _]. split; [|exists (Await []); reflexivity]. intros F. destruct (Pf F) as [(l & L & Sn & Fi & _)|(Hx & _)]; [|cbn; congruence].
      destruct (proj1 Tid _ _ L Fi) as (es1 & d & es2 & Ev & Ed & Fd & Hd). assert (I : In (H3Came d) (events3 t)) by (rewrite Ev; apply in_or_app; right; now left). rewrite <- Ed in Nu. destruct (offered_ends _ _ _ S0 d I Fd Nu) as (ps' & P' & _). congruence. }
  assert (Uw : forall id, script msgs id <> None -> ~ identifiers (side3 (negb (c_server c0))) Uni id).
  { intros id P Nu. destruct (script msgs id) as [ps|] eqn:E; [exact (uni_request _ _ Nu (proj1 (script_request _ _ _ E)))|now destruct P]. }
  destruct w as [id b| | | |id f|id|id| |]; cbn [ground] in G.
  - destruct G as [Nu G]. rewrite Mo in Nu. revert G. apply (offered_uni _ _ _ _ _ _ _ _ S Ks); [unfold me; now rewrite Sv| |exact Nu]. intros [(d & -> & <- & F)|(code & ->)].
    + destruct Le as [[X|(j & X)]|[[X _]|(_ & [(d' & X & Ar)|[(j & k & X & _)|(j & k & X & _)]])]]; try discriminate. injection X as <-. destruct Ar as [(ps & P & _)|(y & _ & _ & X)]; [destruct (uni_request _ _ Nu (proj1 (script_request _ _ _ P)))|congruence].
    + destruct Le as [[X|(j & X)]|[[X _]|(_ & [(d' & X & Ar)|[(j & k & X & P)|(j & k & X & _)]])]]; try discriminate. injection X as <- _. destruct (Uw _ P Nu).
  - destruct G as (seen & u & y & (id & r & _ & _ & T & _) & _). exact (proj1 (Tys _ _ _ T) eq_refl).
  - destruct G as (seen & u & y & (id & r & _ & _ & T & _) & _). exact (proj1 (Tys _ _ _ T) eq_refl).
  - destruct G as (id & r & y & f & z & _ & T & H & Rd & Bad). destruct (proj2 (Tys _ _ _ T) eq_refl) as (ids & St'). destruct (cancels_heeded _ _ H _ St') as (ids' & St2). destruct (cancels_read _ _ _ _ St2 Rd) as (i & ? & -> & _). specialize (Bad 0 0). discriminate.
  - exact (flawless _ _ _ _ _ Clear G).
  - destruct G as (Cr & code & ->). destruct Le as [[X|(j & X)]|[[X _]|(_ & [(d' & X & Ar)|[(j & k & X & _)|(j & k & X & P)]])]]; try discriminate. injection X as <- _.
    destruct (script msgs id) as [ps|] eqn:E; [|now destruct P]. destruct (control_apart (c_server c) _ (proj1 (script_request _ _ _ E))) as [N1 N2]. destruct Cr; contradiction.
  - destruct G as (Sc & M & G). assert (Q : forall ps, script msgs id = Some ps -> False) by (intros ps P; pose proof (proj2 (proj1 (script_request _ _ _ P))) as N; rewrite M in N; discriminate).
    destruct Le as [[->|(j & ->)]|[[-> _]|(_ & [(d & -> & Ar)|[(j & k & -> & P)|(j & k & -> & P)]])]]; destruct G as [(d' & X & E)|(code & X)]; try discriminate.
    + injection X as <-. destruct Ar as [(ps & P & _)|(y & Gr & _)]; [rewrite E in P; exact (Q _ P)|]. pose proof (proj2 (opening_uni _ _ _ Gr)) as N. rewrite E, M in N. destruct (c_server c0); discriminate.
    + injection X as -> _. destruct (script msgs id) as [ps|] eqn:E; [exact (Q _ eq_refl)|now destruct P].
  - unfold outside in G. destruct A as [[W ->]|(So & Rn & _)].
    + rewrite (proj1 (opened_fresh _ Op)) in G. destruct W as [_ W]. rewrite Forall_forall in W.
      destruct Le as [[->|(j & ->)]|[[-> _]|(B & _)]]; [exact G|exact G|now apply G|]. destruct (W _ B) as [X|(j & X)]; discriminate.
    + rewrite Rn in G. pose proof (proj2 (so_core _ _ _ So)) as Sd.
      assert (Kn : forall id ps, script msgs id = Some ps -> ~ foreign c id).
      { intros id ps P (_ & G2 & _). destruct (script_request _ _ _ P) as (Nu & Nt & Ej). destruct G2 as [G2|[Sc G2]]; [exact (G2 Nu)|]. unfold side in Sd. rewrite Sc in Sd. rewrite Sv in Sc.
        destruct (script_reply c0 msgs _ _ Ok Sc Nt) as (q & Nq & _). rewrite <- Jb in Nq. assert (Lq : id / 4 < count c) by (unfold count; apply nth_error_Some; congruence).
        destruct (as_jobs _ _ _ Sd _ _ Lq Nq) as (l' & _ & L' & _). rewrite <- Ej in L'. unfold known in G2. rewrite L' in G2. discriminate. }
      destruct Le as [[->|(j & ->)]|[[-> W]|(_ & [(d & -> & Ar)|[(j & k & -> & P)|(j & k & -> & P)]])]]; try exact G.
      * rewrite (idle_waits _ _ _ Op R W), (proj1 (opened_fresh _ Op)) in Rn. discriminate.
      * destruct Ar as [(ps & P & _)|(y & Gr & _)]; [exact (Kn _ _ P G)|]. destruct G as (G1 & _). rewrite Mo in G1. exact (G1 (opening_uni _ _ _ Gr)).
      * destruct (script msgs j) as [ps|] eqn:E; [exact (Kn _ _ E G)|now destruct P].
  - exact G.
Qed.
