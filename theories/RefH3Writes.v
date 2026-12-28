(** What the layer with the dynamic table writes, before any peer, set
    against what the controller inside has written.

    On the request streams the frames are the controller's, only that a
    field section may be written with references to the dynamic table;
    [RefH3Encodes] says how a peer reads it. The encoder stream has the
    instructions of an HF history of the encoder, whatever the peer has
    acknowledged; the decoder stream has all that this side's reading has
    to report, and nothing else; and the control stream has the SETTINGS
    of the layer in place of the controller's. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFUri HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackCompletion HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Support RefH3Pair RefH3Whole RefH3Press RefH3Joint RefH3Dynamic
  RefH3Follow RefH3Link RefH3Inlet RefH3Heeds RefH3Lone RefH3Relay RefH3Sends RefH3Encodes.
Import ListNotations.
Local Abbreviation req := (identifiers AtClient Bidi).
Local Abbreviation uni_ := (fun y id => identifiers (opposite (me (y_base y))) Uni id).

Section Side.
Variables (r : bool) (room wait : nat).
(** The peer's limits, from its SETTINGS. *)
Definition announced (es : list event3) cap bound := exists id ps b rest st, identifiers (opposite (side3 r)) Uni id /\ RefH3Door.typed (heard es id) Control b /\ read_one Open b = Next (FSettings ps) rest /\
  enter (side3 r) NeedSettings (FSettings ps) = Live st /\ cap = setting_in ps 1 /\ bound = setting_in ps 7.
Definition ledger es (enc : option encoder) l cap := match enc with None => l = [] | Some e => exists bound, announced es cap bound /\ coded cap bound e l end.
(** A field section, as the controller wrote it or anew. *)
Definition head_as cap l id fs z := z = block_of fs \/ exists s, said_in l s fs /\ written_section cap id s /\ z = block_in cap s.
Inductive restates cap l id : bytes -> bytes -> Prop :=
| RS_none : restates cap l id [] []
| RS_more x y fs t z : restates cap l id x y -> fits fs = true -> head_as cap l id fs z -> restates cap l id (x ++ put_message fs t) (y ++ put_frame 1 z ++ put_content t).
Definition nosend a := match a with H3Send _ _ _ => false | _ => true end.
Record wrote es enc (xs : log) (A A' : list action3) l : Prop := {
  wr_requests : exists cap, ledger es enc l cap /\ forall id, req id -> restates cap l id (sent A' id) (sent A id);
  wr_encoder : sent A (my_encoder r) = vint 2 ++ put_orders l;
  wr_decoder : sent A (my_decoder r) = vint 3 ++ flat_map write_feedback (reports xs);
  wr_control : exists g, sent A' (my_control r) = my_hello ++ g /\ sent A (my_control r) = vint 0 ++ settings_of room wait ++ g;
  wr_others : filter nosend A = filter nosend A';
  wr_shut : forall id, shut A id = shut A' id;
  wr_critical : forall id b, In (H3Send id b true) A -> req id;
  wr_order : orderly A' -> forall x a y id, req id -> A = x ++ a :: y -> uses id a = true -> shut x id = false }.

(** ** Small facts *)
Lemma sent_one i b f j : sent [H3Send i b f] j = if i =? j then b else [].
Proof. unfold sent. cbn [flat_map sent1]. destruct (_ =? _); [apply app_nil_r|reflexivity]. Qed.
Lemma announced_more es es' cap bound : announced es cap bound -> announced (es ++ es') cap bound.
Proof.
  intros (id & ps & b & rest & st & A & B & C & D & E). exists id,ps,(b ++ heard es' id),(rest ++ heard es' id),st. split; [exact A|]. split; [rewrite heard_app; now apply typed_more|]. split; [now apply read_more|auto].
Qed.
Lemma ledger_more es es' enc l cap : ledger es enc l cap -> ledger (es ++ es') enc l cap.
Proof. destruct enc as [e|]; [|auto]. intros (b & A & C). exists b. split; [now apply announced_more|exact C]. Qed.
Lemma head_more cap l l' id fs z : head_as cap l id fs z -> head_as cap (l ++ l') id fs z.
Proof. intros [->|(s & S & W)]; [now left|right]. exists s. split; [apply in_or_app; now left|exact W]. Qed.
Lemma restates_more cap l l' id x y : restates cap l id x y -> restates cap (l ++ l') id x y.
Proof. induction 1 as [|x y fs t z _ IH F H]; [constructor|]. constructor; auto. now apply head_more. Qed.
Lemma restates_plain cap cap' id x y : restates cap [] id x y -> restates cap' [] id x y.
Proof. induction 1 as [|x y fs t z _ IH F H]; [constructor|]. constructor; auto. destruct H as [->|(s & [] & _)]. now left. Qed.
Lemma restates_send cap l id x y fs t z : restates cap l id x y -> fits fs = true -> head_as cap l id fs z -> forall b, b = put_frame 1 z ++ put_content t -> restates cap l id (x ++ put_message fs t) (y ++ b).
Proof. intros R F H b ->. now constructor. Qed.

(** One write more that does not touch what the controller has written:
    of this layer, on a stream of its own. *)
Lemma order_snoc (A : list action3) b : (forall x a y id, req id -> A = x ++ a :: y -> uses id a = true -> shut x id = false) -> (forall id, req id -> uses id b = true -> shut A id = false) ->
  forall x a y id, req id -> A ++ [b] = x ++ a :: y -> uses id a = true -> shut x id = false.
Proof.
  intros O N x a y id R E U. destruct y as [|z y _] using rev_ind; [apply app_inj_tail in E as [<- <-]; auto|]. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [E _]. eauto.
Qed.
Lemma wrote_own es enc enc' xs xs' A A' l l' u b : wrote es enc xs A A' l -> u = my_encoder r \/ u = my_decoder r -> (forall cap, ledger es enc l cap -> exists cap', ledger es enc' (l ++ l') cap' /\ (cap' = cap \/ l = [])) ->
  put_orders l' = (if u =? my_encoder r then b else []) -> flat_map write_feedback (reports xs') = flat_map write_feedback (reports xs) ++ (if u =? my_decoder r then b else []) ->
  wrote es enc' xs' (A ++ [H3Send u b false]) A' (l ++ l').
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A8] U L P Q. destruct (uni_apart r) as (U1 & U2 & U3).
  assert (Nr : ~ req u) by (intros R; destruct (apart r _ R) as (_ & N1 & N2), U; congruence). assert (Nc : u <> my_control r) by (destruct U; congruence).
  constructor.
  - destruct A1 as (cap & Le & Re). destruct (L _ Le) as (cap' & Le' & E). exists cap'. split; [exact Le'|]. intros id R. rewrite sent_app, sent_one, (proj2 (Nat.eqb_neq _ _)), app_nil_r by (intros ->; contradiction).
    apply restates_more. destruct E as [->| ->]; [auto|]. apply restates_plain with cap. auto.
  - rewrite sent_app, sent_one, A2, put_orders_app, P. now rewrite <- !app_assoc.
  - rewrite sent_app, sent_one, A3, Q. now rewrite <- !app_assoc.
  - destruct A4 as (g & G1 & G2). exists g. split; [exact G1|]. now rewrite sent_app, sent_one, (proj2 (Nat.eqb_neq _ _) Nc), app_nil_r.
  - rewrite filter_app. cbn [filter nosend]. now rewrite app_nil_r.
  - intros id. rewrite shut_app, A6. unfold shut at 2. cbn. now rewrite orb_false_r.
  - intros id c I. apply in_app_or in I as [I|[I|[]]]; [eauto|discriminate].
  - intros O. apply order_snoc; [now apply A8|]. intros id R E. cbn in E. apply Nat.eqb_eq in E. subst. contradiction.
Qed.
Lemma wrote_skip es enc xs A A' l b fin : wrote es enc xs A A' l -> fin = false -> wrote es enc xs A (A' ++ [H3Send (my_decoder r) b fin]) l.
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A8] ->. destruct (uni_apart r) as (U1 & U2 & U3). constructor; auto.
  - destruct A1 as (cap & Le & Re). exists cap. split; [exact Le|]. intros id R. destruct (apart r _ R) as (_ & N & _). rewrite sent_app, sent_one, (proj2 (Nat.eqb_neq _ _)), app_nil_r by congruence. auto.
  - destruct A4 as (g & G1 & G2). exists g. split; [|exact G2]. now rewrite sent_app, sent_one, (proj2 (Nat.eqb_neq _ _)), app_nil_r by congruence.
  - rewrite filter_app. cbn [filter nosend]. now rewrite app_nil_r.
  - intros id. rewrite shut_app, A6. unfold shut at 3. cbn. now rewrite orb_false_r.
  - intros O. apply A8. intros x a y id E. apply (O x a (y ++ [H3Send (my_decoder r) b false])). rewrite E, <- app_assoc. reflexivity.
Qed.
Lemma orderly_first A a : orderly (A ++ [a]) -> orderly A /\ forall id, uses id a = true -> shut A id = false.
Proof. intros O. split; [intros x c y id E; apply (O x c (y ++ [a])); rewrite E, <- app_assoc; reflexivity|]. intros id U. now apply (O A a [] id). Qed.
Lemma wrote_same es enc xs A A' l a : wrote es enc xs A A' l -> match a with H3Send id b fin => id = my_control r /\ fin = false | _ => True end -> wrote es enc xs (A ++ [a]) (A' ++ [a]) l.
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A8] N. destruct (uni_apart r) as (U1 & U2 & U3).
  assert (Sn : forall X id, id <> my_control r -> sent (X ++ [a]) id = sent X id).
  { intros X id K. rewrite sent_app. destruct a; try apply app_nil_r. destruct N as [-> _]. now rewrite sent_one, (proj2 (Nat.eqb_neq _ _)), app_nil_r by congruence. }
  constructor; rewrite ?Sn by congruence; auto.
  - destruct A1 as (cap & Le & Re). exists cap. split; [exact Le|]. intros id R. destruct (apart r _ R) as (K & _). rewrite !Sn by exact K. auto.
  - destruct A4 as (g & G1 & G2). exists (g ++ sent [a] (my_control r)). rewrite !sent_app, G1, G2, <- !app_assoc. auto.
  - now rewrite !filter_app, A5.
  - intros id. now rewrite !shut_app, A6.
  - intros id b I. apply in_app_or in I as [I|[->|[]]]; [eauto|]. destruct N; discriminate.
  - intros O. apply orderly_first in O as [O1 O2]. apply order_snoc; [now apply A8|]. intros id _ U. rewrite A6. auto.
Qed.

(** ** One write of the controller *)
Lemma press_out_right y e id fs t fin : encoder_ok e -> fits fs = true -> let '(e',cmds,s) := press e id fs in
  press_out y e id (put_message fs t) fin = (set_enc y (Some e'),match cmds with [] => [] | _ => [H3Send (my_encoder (c_server (y_base y))) (flat_map put_instruction cmds) false] end ++ [H3Send id (put_frame 1 (block_in (maximum (dynamic e)) s) ++ put_content t) fin]).
Proof.
  intros O F. pose proof F as F'. unfold fits in F'. apply andb_true_iff in F' as [_ Ln]. apply Nat.ltb_lt in Ln. unfold press_out, put_message. change (put_section 0 0 (map plain_line fs)) with (block_of fs) in *. rewrite (headers_back Open _ _ Ln).
  unfold decompress. rewrite (plain_back (HFQpackTable.start 0) id _ (RefH3Conform.fits_tame _ F) : parse_section lim (HFQpackTable.start 0) id (block_of fs) = _). change (SectionData id 0 0 (map plain_line fs)) with (plain_section id fs). rewrite plain_decoded, F. now destruct (press e id fs) as [[e' cmds] s].
Qed.
Lemma fits_legible fs c : fits fs = true -> (exists f, c = Insert f /\ In f fs) -> legible c.
Proof. intros F (f & -> & I). unfold fits in F. apply andb_true_iff in F as [F _]. rewrite forallb_forall in F. exact (sized_small _ (F _ I)). Qed.
Theorem write1_wrote es y xs A A' l a y' out : c_server (y_base y) = r -> wrote es (y_enc y) xs A A' l -> neat r a -> write1 y a = (y',out) -> exists l', wrote es (y_enc y') xs (A ++ out) (A' ++ [a]) (l ++ l') /\ hears l' = [].
Proof.
  intros Sv W N. destruct (uni_apart r) as (U1 & U2 & U3). assert (Same : match a with H3Send id b fin => id = my_control r /\ fin = false | _ => True end -> (y,[a]) = (y',out) -> exists l', wrote es (y_enc y') xs (A ++ out) (A' ++ [a]) (l ++ l') /\ hears l' = []).
  { intros M [= <- <-]. exists []. rewrite app_nil_r. split; [now apply wrote_same|reflexivity]. }
  destruct a as [id b fin|id code|id code|rs|code]; try (now apply Same). unfold write1. rewrite Sv. destruct N as [(-> & -> & n & ->)|[(-> & ->)|(R & fs & t & F & ->)]].
  - rewrite (proj2 (Nat.eqb_neq _ _) U1), Nat.eqb_refl, frame_not_hello. now apply Same.
  - rewrite Nat.eqb_refl. intros [= <- <-]. exists []. rewrite !app_nil_r. split; [now apply wrote_skip|reflexivity].
  - destruct (apart r _ R) as (N1 & N2 & N3). rewrite (proj2 (Nat.eqb_neq _ _) N2), (proj2 (Nat.eqb_neq _ _) N1). pose proof W as [(cap & Le & Re) A2 A3 A4 A5 A6 A7 A8].
    (* the message itself, after [B] *)
    assert (Last : forall B enc l1 z cap1, wrote es enc xs B A' l1 -> ledger es enc l1 cap1 -> (forall id, req id -> restates cap1 l1 id (sent A' id) (sent B id)) -> head_as cap1 l1 id fs z -> wrote es enc xs (B ++ [H3Send id (put_frame 1 z ++ put_content t) fin]) (A' ++ [H3Send id (put_message fs t) fin]) l1).
    { intros B enc l1 z cap1 [_ B2 B3 B4 B5 B6 B7 B8] Lb Rb H. constructor.
      - exists cap1. split; [exact Lb|]. intros j Rj. rewrite !sent_app, !sent_one. destruct (Nat.eqb_spec id j) as [<-|_]; [|rewrite !app_nil_r; auto]. apply RS_more; auto.
      - now rewrite sent_app, sent_one, (proj2 (Nat.eqb_neq _ _) N3), app_nil_r.
      - now rewrite sent_app, sent_one, (proj2 (Nat.eqb_neq _ _) N2), app_nil_r.
      - destruct B4 as (g & G1 & G2). exists g. now rewrite !sent_app, !sent_one, (proj2 (Nat.eqb_neq _ _) N1), !app_nil_r.
      - rewrite !filter_app, B5. reflexivity.
      - intros j. rewrite !shut_app, B6. reflexivity.
      - intros j c I. apply in_app_or in I as [I|[I|[]]]; [eauto|]. injection I as <- _ _. exact R.
      - intros O. apply orderly_first in O as [O1 O2]. apply order_snoc; [now apply B8|]. intros j _ U. rewrite B6. apply O2. exact U. }
    assert (Plain : (y,[H3Send id (put_message fs t) fin]) = (y',out) -> exists l', wrote es (y_enc y') xs (A ++ out) (A' ++ [H3Send id (put_message fs t) fin]) (l ++ l') /\ hears l' = []).
    { intros [= <- <-]. exists []. rewrite app_nil_r. split; [exact (Last A (y_enc y) l (block_of fs) cap W Le Re (or_introl eq_refl))|reflexivity]. }
    destruct (y_enc y) as [e|] eqn:Ey; [|now apply Plain]. destruct (existsb _ _); [now apply Plain|]. clear Plain. destruct Le as (bound & An & Co). destruct (coded_right _ _ _ _ Co) as (O & M & _).
    pose proof (press_out_right y e id fs t fin O F) as P. destruct (press e id fs) as [[e' cmds] s] eqn:Pr. rewrite P, Sv, M. clear P. set (body := put_frame 1 (block_in cap s) ++ put_content t). intros [= <- <-]. cbn [set_enc y_enc].
    destruct (press_right _ _ _ _ _ _ O F Pr) as (e1 & Up & Em & Ws & Ins). rewrite M in Ws. pose proof (ws_stream _ _ _ Ws) as Si.
    assert (C1 : coded cap bound e1 (l ++ map Told cmds)) by (apply updates_coded with e; [exact Co|exact Up|]; eapply Forall_impl; [|exact Ins]; intros c X; exact (fits_legible _ _ F X)).
    assert (C2 : coded cap bound e' ((l ++ map Told cmds) ++ [Said s fs])) by (apply CO_said with e1; [exact C1|exact Em|now rewrite Si]).
    set (l1 := (l ++ map Told cmds) ++ [Said s fs]) in *. exists (map Told cmds ++ [Said s fs]). split; [|rewrite hears_app, hears_told; reflexivity]. rewrite (app_assoc l). fold l1. assert (Lb : ledger es (Some e') l1 cap) by (exists bound; auto).
    assert (H : head_as cap l1 id fs (block_in cap s)) by (right; exists s; split; [apply in_or_app; right; now left|auto]).
    assert (E2 : put_orders (map Told cmds ++ [Said s fs]) = flat_map put_instruction cmds) by (rewrite put_orders_app; unfold put_orders; rewrite orders_told; apply app_nil_r).
    assert (Mid : forall B, B = A ++ match cmds with [] => [] | _ => [H3Send (my_encoder r) (flat_map put_instruction cmds) false] end -> wrote es (Some e') xs B A' l1).
    { intros B ->. unfold l1. rewrite <- (app_assoc l). destruct cmds as [|c cs].
      - rewrite app_nil_r. constructor; auto; [|now rewrite put_orders_app, E2, app_nil_r]. exists cap. split; [unfold l1 in Lb; now rewrite <- app_assoc in Lb|]. intros j Rj. apply restates_more. auto.
      - apply wrote_own with (enc := Some e) (xs := xs); auto.
        + intros cap0 L0. exists cap. split; [unfold l1 in Lb; now rewrite <- app_assoc in Lb|]. destruct L0 as (b0 & _ & C0). left. destruct (coded_right _ _ _ _ C0) as (_ & M0 & _). congruence.
        + now rewrite Nat.eqb_refl.
        + rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. now rewrite app_nil_r. }
    specialize (Mid _ eq_refl). rewrite app_assoc. apply (Last _ (Some e') l1 (block_in cap s) cap); auto. intros j Rj. pose proof (wr_requests _ _ _ _ _ _ Mid) as (cap0 & (b0 & _ & C0) & R0). destruct (coded_right _ _ _ _ C0) as (_ & M0 & _), (coded_right _ _ _ _ C2) as (_ & M2 & _). replace cap with cap0 by congruence. auto.
Qed.
Theorem writes_wrote es xs : forall acts y A A' l y' out, c_server (y_base y) = r -> wrote es (y_enc y) xs A A' l -> Forall (neat r) acts -> writes y acts = (y',out) -> exists l', wrote es (y_enc y') xs (A ++ out) (A' ++ acts) (l ++ l') /\ hears l' = [].
Proof.
  induction acts as [|a acts IH]; intros y A A' l y' out Sv W N; cbn [writes]; [intros [= <- <-]; exists []; rewrite !app_nil_r; auto|]. inversion N as [|? ? N1 N2]; subst. destruct (write1 y a) as [y1 b] eqn:E. destruct (writes y1 acts) as [y2 d] eqn:G. intros [= <- <-].
  destruct (write1_wrote _ _ _ _ _ _ _ _ _ Sv W N1 E) as (l1 & W1 & H1). assert (S1 : c_server (y_base y1) = c_server (y_base y)).
  { pose proof (writes_same [a] y y1 (b ++ [])) as X. cbn [writes] in X. rewrite E in X. rewrite (X eq_refl). reflexivity. }
  destruct (IH _ _ _ _ _ _ (eq_trans S1 Sv) W1 N2 G) as (l2 & W2 & H2). exists (l1 ++ l2). rewrite hears_app, H1, H2, <- !app_assoc in *. auto.
Qed.

(** ** What an event brings *)
Lemma wrote_more es es' enc xs A A' l : wrote es enc xs A A' l -> wrote (es ++ es') enc xs A A' l.
Proof. intros [(cap & Le & Re) A2 A3 A4 A5 A6 A7 A8]. constructor; auto. exists cap. split; [now apply ledger_more|exact Re]. Qed.
(** The encoder goes on without a word. *)
Lemma wrote_quiet es enc enc' xs A A' l l' : wrote es enc xs A A' l -> (forall cap, ledger es enc l cap -> exists cap', ledger es enc' (l ++ l') cap' /\ (cap' = cap \/ l = [])) -> put_orders l' = [] -> wrote es enc' xs A A' (l ++ l').
Proof.
  intros [(cap & Le & Re) A2 A3 A4 A5 A6 A7 A8] L P. constructor; auto; [|now rewrite put_orders_app, P, app_nil_r]. destruct (L _ Le) as (cap' & Le' & E). exists cap'. split; [exact Le'|]. intros id R. apply restates_more. destruct E as [->| ->]; [auto|]. apply restates_plain with cap. auto.
Qed.
Lemma hear_coded cap bound : forall fuel e deaf x e' deaf' rest l, coded cap bound e l -> hear fuel e deaf x = Some (e',deaf',rest) -> exists fs, coded cap bound e' (l ++ map Heard_ fs) /\ reported x fs rest.
Proof.
  induction fuel as [|n IH]; intros e deaf x e' deaf' rest l C; cbn [hear]; [intros [= <- _ <-]; exists []; rewrite app_nil_r; split; [exact C|constructor]|]. destruct (read_feedback _ _) as [[f z]|] eqn:Rf; [|intros [= <- _ <-]; exists []; rewrite app_nil_r; split; [exact C|constructor]].
  destruct (respond e f) as [e1|] eqn:R; [|discriminate]. intros H. destruct (IH _ _ _ _ _ _ _ (CO_heard _ _ _ _ _ _ C R) H) as (fs & X & Y). exists (f :: fs). cbn [map]. rewrite <- app_assoc in X. split; [exact X|]. exact (reported_trans _ [f] _ _ _ (RP_more _ [] _ _ _ (RP_none _) Rf) Y).
Qed.
(** Before there is an encoder nothing can be said but that a stream is
    given up. *)
Definition quits f := exists id, f = Cancel id.
Lemma hear_idle : forall fuel deaf x e' deaf' rest, hear fuel (fresh 0 0) deaf x = Some (e',deaf',rest) -> exists fs, Forall quits fs /\ reported x fs rest.
Proof.
  induction fuel as [|n IH]; intros deaf x e' deaf' rest; cbn [hear]; [intros [= _ _ <-]; exists []; split; constructor|]. destruct (read_feedback _ _) as [[f z]|] eqn:Rf; [|intros [= _ _ <-]; exists []; split; constructor].
  assert (Q : respond (fresh 0 0) f = None \/ (respond (fresh 0 0) f = Some (fresh 0 0) /\ quits f)) by (destruct f as [i|i|k]; [now left|right; split; [reflexivity|now exists i]|left; cbn; destruct k; reflexivity]).
  destruct Q as [->|[-> Q]]; [discriminate|]. intros H. destruct (IH _ _ _ _ _ H) as (fs & X & Y). exists (f :: fs). split; [now constructor|]. exact (reported_trans _ [f] _ _ _ (RP_more _ [] _ _ _ (RP_none _) Rf) Y).
Qed.
Lemma orders_heard fs : put_orders (map Heard_ fs) = []. Proof. unfold put_orders. replace (orders (map Heard_ fs)) with (@nil instruction); [reflexivity|]. induction fs as [|f fs IH]; [reflexivity|exact IH]. Qed.
Definition told_back es id fs b := exists rest prior, RefH3Door.typed (heard es id) HFH3Control.Decoder rest /\ Forall quits prior /\ reported rest (prior ++ fs) b.
Lemma told_quiet es es' id fs b : heard es' id = heard es id -> told_back es id fs b -> told_back es' id fs b.
Proof. unfold told_back. now intros ->. Qed.
Lemma feedback_in l id b : way_of l id = Feedback b -> In (id,Feedback b) l.
Proof. unfold way_of. destruct (find _ _) as [[i v]|] eqn:Fd; [|discriminate]. apply find_some in Fd as [Fd Fe]. apply Nat.eqb_eq in Fe. cbn in *. now intros <-; subst i. Qed.
(** There is an encoder only when the first frame of the one control stream
    has been read. *)
Record keyed (es : list event3) (y : dyn3) l : Prop := {
  ky_settled : y_enc y <> None -> exists id b, In (id,Greeting b) (y_ways y) /\ way_of (y_ways y) id = Straight;
  ky_one : forall i j b c, In (i,Greeting b) (y_ways y) -> In (j,Greeting c) (y_ways y) -> i = j;
  (** What the encoder has heard is what the one decoder stream says. *)
  ky_ear : forall i j b c, In (i,Feedback b) (y_ways y) -> In (j,Feedback c) (y_ways y) -> i = j;
  ky_none : (forall i b, ~ In (i,Feedback b) (y_ways y)) -> hears l = [];
  ky_heard : forall id b, way_of (y_ways y) id = Feedback b -> told_back es id (hears l) b }.
Definition grew (m m' : mind) := exists ys, m_log m' = m_log m ++ ys.
Lemma grew_refl m m' : m_log m' = m_log m -> grew m m'. Proof. intros E. exists []. now rewrite app_nil_r. Qed.
Lemma grew_trans a b c : grew a b -> grew b c -> grew a c. Proof. intros (x & X) (y & Y). exists (x ++ y). now rewrite Y, X, app_assoc. Qed.
Lemma chew_log who : forall fuel d xs l d' xs' l', chew fuel who d xs l = inl (d',xs',l') -> exists ys, xs' = xs ++ ys.
Proof.
  induction fuel as [|n IH]; intros d xs l d' xs' l'; cbn [chew]; [intros [= _ <- _]; exists []; now rewrite app_nil_r|]. destruct (chew1 _ _ _) as [|f|d1 ys l1]; [intros [= _ <- _]; exists []; now rewrite app_nil_r|discriminate|]. intros E. destruct (IH _ _ _ _ _ _ E) as (zs & ->). exists (ys ++ zs). now rewrite app_assoc.
Qed.
Lemma sweep_log who : forall todo d xs past d' xs' ls, sweep who d xs past todo = inl (d',xs',ls) -> exists ys, xs' = xs ++ ys.
Proof.
  induction todo as [|l todo IH]; intros d xs past d' xs' ls; cbn [sweep]; [intros [= _ <- _]; exists []; now rewrite app_nil_r|]. destruct (chew _ _ _ _ _) as [[[d2 xs2] l2]|f] eqn:C; [|discriminate]. intros E.
  destruct (chew_log _ _ _ _ _ _ _ _ C) as (ys & ->), (IH _ _ _ _ _ _ E) as (zs & ->). exists (ys ++ zs). now rewrite app_assoc.
Qed.
Lemma refresh_log y0 m y1 pre inn : refresh y0 m = Brings y1 pre inn -> grew m (y_in y1) /\ pre = [] /\ y_enc y1 = y_enc y0 /\ y_ways y1 = y_ways y0.
Proof.
  unfold refresh, swept. destruct (sweep _ _ _ _ _) as [[[d xs] ls]|[i f]] eqn:S; [|discriminate]. intros [= <- <- _]. cbn [set_in y_in y_enc y_ways]. split; [|auto]. destruct (sweep_log _ _ _ _ _ _ _ _ S) as (ys & ->). unfold grew, counted. destruct (owes_count _); cbn [m_log]; eexists; [rewrite <- app_assoc|]; reflexivity.
Qed.
Lemma instruct_log : forall fuel m sid x m' rest, instruct fuel m sid x = inl (m',rest) -> grew m m'.
Proof.
  induction fuel as [|n IH]; intros m sid x m' rest; cbn [instruct]; [intros [= <- _]; now apply grew_refl|]. destruct (read_instruction _ _) as [[cmd z]|]; [|destruct (short x); [intros [= <- _]; now apply grew_refl|discriminate]].
  destruct (apply_instruction _ _); [|discriminate]. intros E. apply IH in E. eapply grew_trans; [|exact E]. eexists. reflexivity.
Qed.
Lemma follow_log ls : forall m, grew m (follow m ls).
Proof.
  induction ls as [|l ls IH]; intros m; [now apply grew_refl|]. eapply grew_trans; [|exact (IH _)]. unfold follow1. set (m0 := match lane_of (m_lanes m) (l_id l) with Some _ => m | None => _ end). assert (E : m_log m0 = m_log m) by (unfold m0; now destruct (lane_of _ _)).
  destruct (lane_of (m_lanes m0) _) as [l'|]; [|now apply grew_refl]. destruct (_ && _); [|now apply grew_refl]. eexists. cbn [cease m_log]. now rewrite E.
Qed.

Section Inlet.
Variables (es : list event3) (y : dyn3) (xs : log) (A A' : list action3) (l : list deed).
Hypothesis Sv : c_server (y_base y) = r.
Hypothesis H : heeds es y.
Hypothesis K : keyed es y l.
Hypothesis W : wrote es (y_enc y) xs A A' l.
Definition came_well es' y1 (pre : list action3) := exists l', wrote es' (y_enc y1) xs (A ++ pre) A' (l ++ l') /\ keyed es' y1 (l ++ l') /\ grew (y_in y) (y_in y1).
Lemma ears (e : event3) y1 added l' : y_ways y1 = added ++ y_ways y -> Forall (fun p => is_feedback p = false) added -> hears l' = [] ->
  (forall id b, way_of (y_ways y1) id = Feedback b -> way_of (y_ways y) id = Feedback b /\ heard1 id e = []) ->
  (forall i j b c, In (i,Feedback b) (y_ways y1) -> In (j,Feedback c) (y_ways y1) -> i = j) /\ ((forall i b, ~ In (i,Feedback b) (y_ways y1)) -> hears (l ++ l') = []) /\
  (forall id b, way_of (y_ways y1) id = Feedback b -> told_back (es ++ [e]) id (hears (l ++ l')) b).
Proof.
  intros E F Hl S. destruct K as [_ _ K3 K4 K5].
  assert (Old : forall i b, In (i,Feedback b) (y_ways y1) -> In (i,Feedback b) (y_ways y)) by (intros i b I; rewrite E in I; apply in_app_or in I as [I|I]; [rewrite Forall_forall in F; specialize (F _ I); discriminate|exact I]).
  rewrite hears_app, Hl, app_nil_r. split; [eauto|]. split; [intros N; apply K4; intros i b I; apply (N i b); rewrite E; apply in_or_app; now right|].
  intros id b Wy. destruct (S _ _ Wy) as [S1 S2]. apply told_quiet with es; [now rewrite heard_snoc, S2, app_nil_r|auto].
Qed.
Lemma same_well e y1 added : y_enc y1 = y_enc y -> y_in y1 = y_in y -> y_ways y1 = added ++ y_ways y -> Forall (fun p => is_control p = false /\ is_feedback p = false) added -> (forall id b, In (id,Greeting b) (y_ways y) -> way_of (y_ways y) id = Straight -> way_of (y_ways y1) id = Straight) ->
  (forall id b, way_of (y_ways y1) id = Feedback b -> way_of (y_ways y) id = Feedback b /\ heard1 id e = []) -> came_well (es ++ [e]) y1 [].
Proof.
  intros E1 E2 E3 F S S2. destruct (ears e y1 added [] E3 ltac:(eapply Forall_impl; [|exact F]; cbn; tauto) eq_refl S2) as (J1 & J2 & J3). exists []. rewrite !app_nil_r in *. rewrite E1. split; [now apply wrote_more|]. split; [|apply grew_refl; now rewrite E2]. destruct K as [K1 K2 _ _ _].
  assert (Old : forall i b, In (i,Greeting b) (y_ways y1) -> In (i,Greeting b) (y_ways y)) by (intros i b I; rewrite E3 in I; apply in_app_or in I as [I|I]; [rewrite Forall_forall in F; destruct (F _ I); discriminate|exact I]).
  constructor; [|eauto|exact J1|exact J2|exact J3]. rewrite E1. intros N. destruct (K1 N) as (id & b & I & Wy). exists id,b. split; [rewrite E3; apply in_or_app; now right|eauto].
Qed.
Lemma uni_well d y1 pre inn : uni_ y (r3_sid d) -> came_uni y d = Brings y1 pre inn -> came_well (es ++ [H3Came d]) y1 pre.
Proof.
  pose proof same_well as Sw. pose proof ears as Ear. intros U. set (id := r3_sid d) in *. set (es' := es ++ [H3Came d]). pose proof (hd_wire _ _ H id U) as Wi. pose proof K as [K1 K2 K3 K4 K5].
  assert (Oth : forall w', is_feedback (id,w') = false -> forall j b, way_of ((id,w') :: y_ways y) j = Feedback b -> way_of (y_ways y) j = Feedback b /\ heard1 j (H3Came d) = []).
  { intros w' N j b. rewrite way_new. destruct (Nat.eqb_spec id j) as [->|Nq]; [intros ->; discriminate|]. intros J. split; [exact J|]. cbn [heard1]. change (r3_sid d) with id. now rewrite (proj2 (Nat.eqb_neq _ _) Nq). }
  assert (Eq : forall w, way_of (y_ways y) id = w -> (match w with Straight => False | _ => True end) -> forall w' j b, In (j,Greeting b) (y_ways y) -> way_of (y_ways y) j = Straight -> way_of ((id,w') :: y_ways y) j = Straight).
  { intros w E N w' j b _ J. rewrite way_new. destruct (Nat.eqb_spec id j) as [->|_]; [|exact J]. rewrite E in J. rewrite J in N. destruct N. }
  assert (St : (match way_of (y_ways y) id with Straight => False | _ => True end) -> forall b fin, straight y id b fin = Brings y1 pre inn -> came_well es' y1 pre).
  { intros N b fin. unfold straight. intros [= <- <- _]. apply Sw with (added := [(id,Straight)]); auto; cbn [set_ways y_ways]; [|exact (Oth Straight eq_refl)]. intros j c I J. rewrite way_new. destruct (_ =? _); auto. }
  assert (Gr : forall b fin, RefH3Door.typed (heard es' id) Control b -> y_enc y = None -> (forall j c, In (j,Greeting c) (y_ways y) -> j = id) -> (match way_of (y_ways y) id with Straight => False | _ => True end) -> greeting_came y id b fin = Brings y1 pre inn -> came_well es' y1 pre).
  { intros b fin Ty En On Ns. specialize (St Ns). unfold greeting_came.
    assert (Kd : forall w e0 l', hears l' = [] -> (e0 = None \/ w = [(id,Straight);(id,Greeting [])]) -> (w = [(id,Greeting b)] \/ w = [(id,Straight);(id,Greeting [])]) -> keyed es' (set_enc (set_ways y (w ++ y_ways y)) e0) (l ++ l')).
    { intros w e0 l' Hl E0 Ew. destruct (Ear (H3Came d) (set_enc (set_ways y (w ++ y_ways y)) e0) w l' eq_refl) as (J1 & J2 & J3); [destruct Ew as [->| ->]; repeat constructor|exact Hl| |].
      { cbn [set_enc set_ways y_ways]. destruct Ew as [->| ->]; [exact (Oth (Greeting b) eq_refl)|]. cbn [app]. intros j c. rewrite way_new. destruct (Nat.eqb_spec id j) as [->|Nq]; [discriminate|]. intros J. apply (Oth (Greeting [])); auto. }
      constructor; [| |exact J1|exact J2|exact J3]; cbn [set_enc set_ways y_enc y_ways].
      - intros N. destruct E0 as [->| ->]; [congruence|]. exists id,[]. split; [right; now left|]. cbn [app]. now rewrite way_new, Nat.eqb_refl.
      - assert (All : forall j c, In (j,Greeting c) (w ++ y_ways y) -> j = id) by (intros j c I; apply in_app_or in I as [I|I]; [destruct Ew as [->| ->]; cbn in I; intuition congruence|eauto]). intros i j c1 c2 I J. rewrite (All _ _ I), (All _ _ J). reflexivity. }
    assert (Wt : (if fin then straight y id (vint 0 ++ b) fin else Brings (set_ways y ((id,Greeting b) :: y_ways y)) [] []) = Brings y1 pre inn -> came_well es' y1 pre).
    { destruct fin; [apply St|]. intros [= <- <- _]. exists []. rewrite !app_nil_r. cbn [set_ways y_enc y_in]. split; [now apply wrote_more|]. split; [|now apply grew_refl]. pose proof (Kd [(id,Greeting b)] None [] eq_refl (or_introl eq_refl) (or_introl eq_refl)) as X. rewrite app_nil_r in X. destruct X as [X1 X2 X3 X4 X5]. constructor; [cbn [set_ways y_enc]; congruence|exact X2|exact X3|exact X4|exact X5]. }
    destruct (read_one Open b) as [| | | |f z] eqn:R; try (now apply Wt); [now apply St|]. destruct f; try (now apply St). destruct (enter _ _ _) as [st|] eqn:Ent; [|now apply St]. destruct (adopt _ _) as [e x] eqn:Ad. set (hz := my_hello ++ z). intros [= <- <- _].
    destruct (adopt_steps _ _ _ _ Ad) as (cmds & Up & Ex & Fc). exists (map Told cmds). cbn [set_enc set_ways y_enc y_in]. split; [|split; [exact (Kd _ (Some e) _ (hears_told cmds) (or_intror eq_refl) (or_intror eq_refl))|now apply grew_refl]].
    apply (wrote_more _ [H3Came d]) in W. fold es' in W. rewrite En in W. assert (Lg : forall cap, ledger es' None l cap -> exists cap', ledger es' (Some e) (l ++ map Told cmds) cap' /\ (cap' = cap \/ l = [])).
    { intros cap0 L0. cbn in L0. rewrite L0. exists (setting_in pairs 1). split; [|now right]. exists (setting_in pairs 7). split.
      - exists id,pairs,b,z,st. unfold me in Ent, U. rewrite Sv in Ent, U. auto 7.
      - apply updates_coded with (fresh (setting_in pairs 1) (setting_in pairs 7)); [constructor|exact Up|exact Fc]. }
    assert (Po : put_orders (map Told cmds) = x) by (unfold put_orders; now rewrite orders_told, Ex). rewrite Sv.
    destruct x as [|x0 x]; [rewrite app_nil_r; now apply wrote_quiet with None|]. apply wrote_own with (enc := None) (xs := xs); auto; [now rewrite Nat.eqb_refl|]. destruct (uni_apart r) as (_ & _ & U3). rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. now rewrite app_nil_r. }
  assert (Fb : forall b, (match way_of (y_ways y) id with Straight => False | _ => True end) -> told_back es' id (hears l) b -> (forall j c, In (j,Feedback c) (y_ways y) -> j = id) -> feedback_came y id b = Brings y1 pre inn -> came_well es' y1 pre).
  { intros b Ns (rest & prior & T1 & T2 & T3) Only. unfold feedback_came.
    assert (Fk : forall z l', told_back es' id (hears (l ++ l')) z -> let ws := (id,Feedback z) :: y_ways y in
      (forall i j b c, In (i,Feedback b) ws -> In (j,Feedback c) ws -> i = j) /\ ((forall i b, ~ In (i,Feedback b) ws) -> hears (l ++ l') = []) /\ (forall j b, way_of ws j = Feedback b -> told_back es' j (hears (l ++ l')) b)).
    { intros z l' Tb ws. assert (All : forall j c, In (j,Feedback c) ws -> j = id) by (intros j c [J|J]; [congruence|eauto]). split; [intros i j c1 c2 I J; rewrite (All _ _ I), (All _ _ J); reflexivity|]. split; [intros N; destruct (N id z); now left|].
      intros j c J. assert (j = id) as -> by exact (All _ _ (feedback_in _ _ _ J)). unfold ws in J. rewrite way_new, Nat.eqb_refl in J. now injection J as <-. } destruct (hear _ _ _ _) as [[[e df] z]|] eqn:He; [|discriminate]. intros [= <- <- _]. destruct (y_enc y) as [e0|] eqn:En.
    2: { destruct (hear_idle _ _ _ _ _ _ He) as (fs & Q & Rb). destruct (wr_requests _ _ _ _ _ _ W) as (cap & L0 & _). cbn in L0. exists []. rewrite !app_nil_r. cbn [set_ways set_deaf set_enc y_enc y_in y_ways].
      destruct (Fk z []) as (J1 & J2 & J3). { rewrite app_nil_r, L0 in *. cbn [hears flat_map] in *. rewrite app_nil_r in T3. exists rest,(prior ++ fs). split; [exact T1|]. split; [now apply Forall_app|]. rewrite app_nil_r. exact (reported_trans _ _ _ _ _ T3 Rb). }
      rewrite app_nil_r in *. split; [now apply wrote_more|]. split; [|now apply grew_refl]. constructor; cbn [set_ways set_deaf set_enc y_enc y_ways]; [congruence| |exact J1|exact J2|exact J3].
      intros i j c1 c2 [I|I] [J|J]; try discriminate; eauto. }
    pose proof W as W0. destruct (wr_requests _ _ _ _ _ _ W) as (cap & (bound & An & Co) & _). destruct (hear_coded _ _ _ _ _ _ _ _ _ _ Co He) as (fs & Co' & Rb). destruct (Fk z (map Heard_ fs)) as (J1 & J2 & J3).
    { exists rest,prior. split; [exact T1|]. split; [exact T2|]. rewrite hears_app, hears_heard, app_assoc. exact (reported_trans _ _ _ _ _ T3 Rb). }
    exists (map Heard_ fs). rewrite app_nil_r. cbn [set_ways set_deaf set_enc y_enc y_in y_ways]. split; [|split; [|now apply grew_refl]].
    - apply wrote_quiet with (Some e0); [now apply wrote_more| |apply orders_heard]. intros cap0 (b0 & _ & C0). exists cap. split; [exists bound; split; [now apply announced_more|exact Co']|]. left. destruct (coded_right _ _ _ _ C0) as (_ & M0 & _), (coded_right _ _ _ _ Co) as (_ & M1 & _). congruence.
    - constructor; cbn [set_ways set_deaf set_enc y_enc y_ways]; [| |exact J1|exact J2|exact J3].
      + intros _. destruct (K1 ltac:(congruence)) as (j & c & I & J). exists j,c. split; [now right|]. exact (Eq _ eq_refl Ns _ _ _ I J).
      + intros i j c1 c2 [I|I] [J|J]; try discriminate; eauto. }
  assert (Ins : forall b, (match way_of (y_ways y) id with Straight => False | _ => True end) -> instructions_came y id b = Brings y1 pre inn -> came_well es' y1 pre).
  { intros b Ns. unfold instructions_came. destruct (instruct _ _ _ _) as [[m z]|] eqn:I; [|discriminate]. intros R. destruct (refresh_log _ _ _ _ _ R) as (G & -> & E1 & E2). cbn [set_ways y_enc y_ways] in *. exists []. rewrite !app_nil_r, E1. split; [now apply wrote_more|]. split; [|exact (grew_trans _ _ _ (instruct_log _ _ _ _ _ _ I) G)].
    destruct (Ear (H3Came d) y1 [(id,Instructions z)] [] ltac:(now rewrite E2) ltac:(repeat constructor) eq_refl) as (P1 & P2 & P3); [rewrite E2; exact (Oth (Instructions z) eq_refl)|]. rewrite app_nil_r in P2, P3.
    constructor; [| |exact P1|exact P2|exact P3]; rewrite ?E1, E2.
    - intros N. destruct (K1 N) as (j & c & J1 & J2). exists j,c. split; [now right|]. exact (Eq _ eq_refl Ns _ _ _ J1 J2).
    - intros i j c1 c2 [J1|J1] [J2|J2]; try discriminate; eauto. }
  unfold came_uni. cbv zeta. fold id. destruct (way_of (y_ways y) id) as [b|b| |b|b] eqn:Wy.
  - destruct Wi as (W1 & _ & W3). assert (He : heard es' id = b ++ r3_data d) by (unfold es', id in *; rewrite heard_here, W1; reflexivity).
    assert (Un : Brings (set_ways y ((id,Untyped (b ++ r3_data d)) :: y_ways y)) [] [] = Brings y1 pre inn -> came_well es' y1 pre) by (intros [= <- <- _]; apply Sw with (added := [(id,Untyped (b ++ r3_data d))]); auto; cbn [set_ways y_ways]; [exact (Eq _ eq_refl I _)|exact (Oth (Untyped _) eq_refl)]).
    destruct (read_type _ _ _) as [q| |k z] eqn:R; [destruct (r3_fin d); [now apply St|exact Un]|destruct (r3_fin d); [now apply St|exact Un]|]. assert (Ty : RefH3Door.typed (heard es' id) k z) by (rewrite He; exact R).
    destruct k; try (now apply St); destruct (existsb _ _) eqn:Ex; try discriminate; cbn [came_typed].
    + assert (No : forall j c, ~ In (j,Greeting c) (y_ways y)) by (intros j c J; assert (X : existsb is_control (y_ways y) = true) by (apply existsb_exists; eexists; split; [exact J|reflexivity]); congruence).
      apply Gr; auto; [destruct (y_enc y) eqn:En; [|reflexivity]; destruct (K1 ltac:(congruence)) as (j & c & J & _); destruct (No _ _ J)|intros j c J; destruct (No _ _ J)].
    + destruct (r3_fin d); [discriminate|]. now apply Ins.
    + destruct (r3_fin d); [discriminate|]. assert (No : forall j c, ~ In (j,Feedback c) (y_ways y)) by (intros j c J; assert (X : existsb is_feedback (y_ways y) = true) by (apply existsb_exists; eexists; split; [exact J|reflexivity]); congruence).
      apply Fb; [exact I|rewrite (K4 No); exists z,[]; split; [exact Ty|]; split; constructor|intros j c J; destruct (No _ _ J)].
  - destruct Wi as (W1 & _). assert (I : In (id,Greeting b) (y_ways y)). { unfold way_of in Wy. destruct (find _ _) as [[i v]|] eqn:Fd; [|discriminate]. apply find_some in Fd as [Fd Fe]. apply Nat.eqb_eq in Fe. cbn in Fe, Wy. subst. exact Fd. }
    cbn [came_typed]. apply Gr; auto; [unfold es', id in *; rewrite heard_here; now apply typed_more| |intros j c J; exact (K2 _ _ _ _ J I)].
    destruct (y_enc y) eqn:En; [|reflexivity]. destruct (K1 ltac:(congruence)) as (j & c & J & J'). rewrite (K2 _ _ _ _ J I), Wy in J'. discriminate.
  - intros [= <- <- _]. apply Sw with (added := []); auto. intros j b J. split; [exact J|]. cbn [heard1]. change (r3_sid d) with id. destruct (Nat.eqb_spec id j) as [<-|_]; [congruence|reflexivity].
  - cbn [came_typed]. destruct (r3_fin d); [discriminate|]. now apply Ins.
  - cbn [came_typed]. destruct (r3_fin d); [discriminate|]. apply Fb; [exact I| |intros j c J; exact (K3 _ _ _ _ J (feedback_in _ _ _ Wy))].
    destruct (K5 _ _ Wy) as (rest & prior & T1 & T2 & T3). exists (rest ++ r3_data d),prior. split; [unfold es', id in *; rewrite heard_here; now apply typed_more|]. split; [exact T2|now apply reported_more].
Qed.
Theorem inlet_well e y1 pre inn : inlet y e = Brings y1 pre inn -> came_well (es ++ [e]) y1 pre.
Proof.
  assert (Quiet : (forall id b, way_of (y_ways y) id = Feedback b -> heard1 id e = []) -> forall z, Brings y [] [z] = Brings y1 pre inn -> came_well (es ++ [e]) y1 pre) by (intros Q z [= <- <- _]; apply same_well with (added := []); eauto).
  destruct e as [p|d|id code|id code| | |id]; cbn [inlet]; try (now apply Quiet).
  - destruct (peer_uni _ _) eqn:U; [apply peer_uni_right in U; now apply uni_well|].
    assert (Nh : forall id b, way_of (y_ways y) id = Feedback b -> heard1 id (H3Came d) = []).
    { intros id b Wy. cbn [heard1]. destruct (Nat.eqb_spec (r3_sid d) id) as [E|_]; [|reflexivity]. pose proof (hd_ways _ _ H _ _ (feedback_in _ _ _ Wy)) as V. rewrite <- E in V. apply peer_uni_right in V. congruence. }
    destruct (request_id _); [|now apply Quiet]. unfold came_request. cbv zeta.
    assert (Rf : forall m, m_log m = m_log (y_in y) -> refresh y m = Brings y1 pre inn -> came_well (es ++ [H3Came d]) y1 pre).
    { intros m Em R. destruct (refresh_log _ _ _ _ _ R) as (G & -> & E1 & E2). destruct (ears (H3Came d) y1 [] [] E2 ltac:(constructor) eq_refl) as (J1 & J2 & J3); [rewrite E2; eauto|]. exists []. rewrite !app_nil_r in *. rewrite E1. split; [now apply wrote_more|]. split; [destruct K as [K1 K2 _ _ _]; constructor; [rewrite E1, E2; exact K1|rewrite E2; exact K2|exact J1|exact J2|exact J3]|]. destruct G as (ys & G). exists ys. now rewrite G, Em. }
    destruct (lane_of _ _) as [q|]; [destruct (l_quit q); [intros [= <- <- _]; apply same_well with (added := []); eauto|now apply Rf]|]. destruct (c_server _); [now apply Rf|now apply Quiet].
  - destruct (way_of _ _); try discriminate; now apply Quiet.
  - destruct (_ =? _); [discriminate|now apply Quiet].
Qed.
End Inlet.
End Side.

(** ** Runs *)
Lemma idle_waits c0 t c : opened3 c0 -> runs3 c0 t c -> Forall idle3 (events3 t) -> c = c0.
Proof.
  intros Op. induction 1 as [|t c e R IH]; intros F; [reflexivity|]. rewrite events3_snoc in F. apply Forall_app in F as [F1 F2]. rewrite (IH F1). destruct (opened_waits _ Op) as [W _]. unfold conn3_did. rewrite W. inversion F2 as [|? ? [->|(id & ->)] _]; subst; reflexivity.
Qed.
Lemma woken c0 t c e : opened3 c0 -> runs3 c0 t c -> c_life c <> Waiting3 -> c_life (fst (conn3_did c e)) <> Waiting3.
Proof.
  intros Op R N L. pose proof (R3_step _ _ _ e R) as R1. destruct (live_alive _ _ _ Op R1 (or_introl L)) as [[[_ F] E]|(_ & X & _)]; [|congruence]. rewrite events3_snoc in F. apply Forall_app in F as [F _]. apply N. rewrite (idle_waits _ _ _ Op R F). exact (proj1 (opened_waits _ Op)).
Qed.
Lemma feed_neat c0 : opened3 c0 -> forall es t c, runs3 c0 t c -> c_life c <> Waiting3 -> Forall (neat (c_server c0)) (snd (feed c es)) /\ c_life (fst (feed c es)) <> Waiting3.
Proof.
  intros Op. induction es as [|e es IH]; intros t c R N; cbn [feed]; [split; [constructor|exact N]|]. pose proof (woken _ _ _ e Op R N) as N1. destruct (IH _ _ (R3_step _ _ _ e R) N1) as [A B].
  destruct (runs_neat _ _ _ e Op R) as [[C _]|(X & _)]; [|congruence]. assert (S : live c \/ snd (conn3_did c e) = []).
  { unfold conn3_did. destruct (c_life c) eqn:L; [now left; left|now left; right|now right|now right]. }
  destruct (conn3_did c e) as [c1 a]. cbn [fst snd] in *. destruct (feed c1 es) as [c2 b]. cbn [fst snd] in *. split; [|exact B]. apply Forall_app. split; [|exact A]. destruct S as [S| ->]; [|constructor]. now rewrite <- (proj1 (live_lanes _ _ _ Op R S)).
Qed.
Lemma sendless_writes y : forall acts, Forall sendless acts -> writes y acts = (y,acts).
Proof. induction 1 as [|a acts S F IH]; [reflexivity|]. cbn [writes]. replace (write1 y a) with (y,[a]) by (now destruct a). now rewrite IH. Qed.
(** The role stays. *)
Lemma runs_server c0 t c : opened3 c0 -> runs3 c0 t c -> c_server c = c_server c0.
Proof.
  intros Op R. pose proof (coursed _ _ _ Op R) as C. clear R. induction C as [t c A|t c _ _ F|t c A|t c e w A _ _|t c e C IH _].
  - exact (proj1 (opened_way _ _ _ Op A)).
  - exact (proj1 F).
  - exact (proj1 (opened_way _ _ _ Op A)).
  - exact (proj1 (opened_way _ _ _ Op A)).
  - exact IH.
Qed.
Lemma reports_step xs ys : flat_map write_feedback (reports (xs ++ ys)) = flat_map write_feedback (reports xs) ++ flat_map write_feedback (reports ys). Proof. now rewrite reports_app, flat_map_app. Qed.

(** How the writes stand after a run. Before the handshake there are none;
    a connection that never got through it has only been given up. Else
    [A] is what the layer has written while it was live, and what is left
    belongs to giving up. *)
Inductive written_so (c0 : conn3) room wait (T : trace3) (y : dyn3) (t : trace3) : Prop :=
| WS_asleep : c_life (y_base y) = Waiting3 -> acts3 T = [] -> acts3 t = [] -> y_enc y = None -> m_log (y_in y) = [] -> y_ways y = [] -> written_so c0 room wait T y t
| WS_never : ~ live (y_base y) -> acts3 T = acts3 t -> Forall sendless (acts3 T) -> written_so c0 room wait T y t
| WS_awake A tail l E late : c_life (y_base y) <> Waiting3 -> acts3 T = A ++ tail -> wrote (c_server c0) room wait (events3 T) (y_enc y) (m_log (y_in y)) A (acts3 t) l -> events3 T = E ++ late -> (live (y_base y) -> late = []) -> keyed E y l ->
    (tail = [] \/ exists w, c_life (y_base y) = Failed3 w /\ tail = lost (y_base y) ++ [H3Close (code3 w)]) -> written_so c0 room wait T y t.
Section Runs.
Variables (c0 : conn3) (room wait : nat).
Hypothesis Op : opened3 c0.
Local Abbreviation y0 := (dyn3_open c0 room wait).
(** What follows the inlet: the controller is fed, the layer follows, and
    both write. *)
Lemma carry_wrote y y1 pre inn es t A l : c_server (y_base y) = c_server c0 -> y_base y1 = y_base y -> runs3 c0 t (y_base y) -> c_life (y_base y) <> Waiting3 ->
  wrote (c_server c0) room wait es (y_enc y1) (m_log (y_in y)) (A ++ pre) (acts3 t) l -> keyed es y1 l -> grew (y_in y) (y_in y1) ->
  let '(y2,out) := carry_on y y1 pre inn in exists l', wrote (c_server c0) room wait es (y_enc y2) (m_log (y_in y2)) (A ++ out) (acts3 (t ++ fed (y_base y) inn)) l' /\ keyed es y2 l' /\ c_life (y_base y2) <> Waiting3.
Proof.
  intros Sv Eb R N W K G. destruct (feed_neat _ Op inn _ _ R N) as [Ne N2]. destruct (fed_right _ inn _ _ R) as (_ & _ & Ea). unfold carry_on. rewrite Eb. destruct (feed (y_base y) inn) as [c acts] eqn:Fe. cbn [fst snd] in *.
  set (m := follow (y_in y1) (m_lanes (c_in c))). destruct (writes _ acts) as [y3 o] eqn:Wr. pose proof (writes_same _ _ _ _ Wr) as E3.
  assert (G2 : grew (y_in y) m) by (exact (grew_trans _ _ _ G (follow_log _ _))). destruct G2 as (ys & G2).
  assert (W1 : wrote (c_server c0) room wait es (y_enc y1) (m_log m) ((A ++ pre) ++ report_out y m) (acts3 t) l).
  { unfold report_out. rewrite G2, skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app]. rewrite Sv. destruct (flat_map write_feedback (reports ys)) as [|b x] eqn:Z.
    - rewrite app_nil_r. destruct W as [W1 W2 W3 W4 W5 W6 W7 W8]. constructor; auto. now rewrite reports_step, Z, app_nil_r.
    - rewrite <- (app_nil_r l). apply wrote_own with (enc := y_enc y1) (xs := m_log (y_in y)); auto.
      + intros cap L. exists cap. rewrite app_nil_r. auto.
      + destruct (uni_apart (c_server c0)) as (_ & _ & U). now rewrite (proj2 (Nat.eqb_neq _ _) U).
      + now rewrite Nat.eqb_refl, reports_step, Z. }
  assert (Sc : c_server c = c_server c0) by (destruct (fed_right _ inn _ _ R) as (Rf & _); rewrite Fe in Rf; exact (runs_server _ _ _ Op Rf)).
  destruct (writes_wrote (c_server c0) room wait es (m_log m) acts (set_in (set_base y1 c) m) _ _ _ _ _ Sc W1 Ne Wr) as (l' & W2 & Hl). exists (l ++ l'). rewrite E3 in *. cbn [set_enc set_in set_base y_enc y_in y_base] in *. unfold acts3 in *. rewrite flat_map_app, Ea. rewrite <- !app_assoc in *. split; [exact W2|]. split; [|exact N2].
  destruct K as [K1 K2 K3 K4 K5]. constructor; cbn [set_enc set_in set_base y_enc y_ways]; rewrite ?hears_app, ?Hl, ?app_nil_r; [|exact K2|exact K3|exact K4|exact K5]. intros X. apply K1. intros Z. apply X. clear -Wr Z.
  assert (Q : forall acts y y' o, writes y acts = (y',o) -> y_enc y = None -> y_enc y' = None).
  { clear. induction acts as [|a acts IH]; intros y y' o; cbn [writes]; [now intros [= <- _]|]. destruct (write1 y a) as [y1 b] eqn:E. destruct (writes y1 acts) as [y2 d] eqn:G. intros [= <- _] En. apply (IH _ _ _ G). unfold write1 in E. rewrite En in E. destruct a; try (injection E as <- _; exact En). destruct (_ =? _); [injection E as <- _; exact En|]. destruct (_ =? _); injection E as <- _; exact En. }
  exact (Q _ _ _ _ Wr Z).
Qed.
Lemma openings_wrote y es : c_server (y_base y) = c_server c0 -> y_room y = room -> y_wait y = wait -> wrote (c_server c0) room wait es None [] (openings y) (hello (c_server c0)) [].
Proof.
  intros Sv Er Ew. unfold openings. rewrite Sv, Er, Ew. set (r := c_server c0). destruct (uni_apart r) as (U1 & U2 & U3). constructor.
  - exists 0. split; [reflexivity|]. intros id R. destruct (apart r _ R) as (N1 & N2 & N3).
    assert (E1 : sent (hello r) id = []) by (unfold hello, sent; cbn [flat_map sent1]; now rewrite !(proj2 (Nat.eqb_neq _ _)) by congruence). assert (E2 : sent [H3Send (my_control r) (vint 0 ++ settings_of room wait) false; H3Send (my_decoder r) (vint 3) false; H3Send (my_encoder r) (vint 2) false] id = []) by (unfold sent; cbn [flat_map sent1]; now rewrite !(proj2 (Nat.eqb_neq _ _)) by congruence).
    rewrite E1, E2. constructor.
  - unfold sent. cbn [flat_map sent1]. rewrite Nat.eqb_refl, !(proj2 (Nat.eqb_neq _ _)) by congruence. reflexivity.
  - unfold sent. cbn [flat_map sent1]. rewrite Nat.eqb_refl, !(proj2 (Nat.eqb_neq _ _)) by congruence. reflexivity.
  - exists []. unfold hello, sent. cbn [flat_map sent1]. rewrite Nat.eqb_refl, !(proj2 (Nat.eqb_neq _ _)) by congruence. rewrite !app_nil_r. auto.
  - reflexivity.
  - reflexivity.
  - intros id b [I|[I|[I|[]]]]; discriminate.
  - intros _ x a z id R E U. exfalso. assert (I : In a [H3Send (my_control r) (vint 0 ++ settings_of room wait) false; H3Send (my_decoder r) (vint 3) false; H3Send (my_encoder r) (vint 2) false]) by (rewrite E; apply in_or_app; right; now left).
    destruct (apart r _ R) as (N1 & N2 & N3). destruct I as [<-|[<-|[<-|[]]]]; cbn [uses] in U; apply Nat.eqb_eq in U; congruence.
Qed.
Theorem nested_wrote T y t : nested y0 T y t -> written_so c0 room wait T y t.
Proof.
  induction 1 as [|T y t e N IH]; [apply WS_asleep; try reflexivity; exact (proj1 (opened_waits _ Op))|].
  destruct (lone_reads c0 Op _ _ _ _ (nested_lone _ _ _ _ N)) as (Rm & Wt & Rd & _). destruct (nested_runs _ _ _ _ _ _ N) as (c & R & B).
  assert (Ov : ~ live (y_base y) -> dyn3_did y e = (y,[]) /\ given y e = []) by (intros L; unfold dyn3_did, given; destruct (c_life (y_base y)) eqn:Li; [destruct L; now left|destruct L; now right|auto|auto]).
  destruct IH as [Li A1 A2 En Lg Wy|L A S|A tail l Ev late Li A0 W Ee Lt K Tl].
  - (* before the handshake *)
    assert (E : y_base y = c) by (destruct B as [E|(_ & w & E)]; [exact E|rewrite E in Li; discriminate]). subst c.
    assert (Ec : y_base y = c0) by (destruct (live_alive _ _ _ Op R (or_introl Li)) as [[_ E]|(_ & X & _)]; [exact E|congruence]). destruct (opened_waits _ Op) as [W0 L0].
    destruct (fed_right _ [e] _ _ R) as (R1 & _ & Ea). cbn [feed] in Ea, R1. assert (Ca : forall pre, let m0 := y_in y in
      carry_on y y pre [e] = let '(c',a) := conn3_did (y_base y) e in let m := follow (y_in y) (m_lanes (c_in c')) in let '(y2,o) := writes (set_in (set_base y c') m) a in (y2,pre ++ report_out y m ++ o)) by (intros pre; unfold carry_on; cbn [feed]; destruct (conn3_did (y_base y) e) as [c' a]; now rewrite app_nil_r).
    assert (Fd : fed (y_base y) (given y e) = [(e,snd (conn3_did (y_base y) e))]) by (unfold given; now rewrite Li).
    destruct (runs_neat _ _ _ e Op R) as [[_ X]|(_ & (p & -> & Al) & rest & Sn & Nr)].
    + destruct (X Li) as [Na Sl]. clear X. assert (D : dyn3_did y e = carry_on y y [] [e]) by (unfold dyn3_did; rewrite Li; destruct e; try reflexivity; now rewrite (Na _ eq_refl)).
      rewrite Fd, D, Ca. assert (La : m_lanes (c_in (fst (conn3_did (y_base y) e))) = []).
      { rewrite Ec. unfold conn3_did. rewrite W0. destruct e; try (cbn; exact L0). now rewrite (Na _ eq_refl). }
      destruct (conn3_did (y_base y) e) as [c' a] eqn:Cd. cbn [fst snd] in *. rewrite La. cbn [follow fold_left]. rewrite (sendless_writes _ _ Sl). cbn [fst snd app]. unfold report_out. rewrite skipn_all. cbn [reports flat_map app].
      assert (Dis : (c' = c0 /\ a = []) \/ ~ live c').
      { rewrite Ec in Cd. unfold conn3_did in Cd. rewrite W0 in Cd. destruct e; try (injection Cd as <- <-; first [now left|right; intros [Z|Z]; discriminate]). rewrite (Na _ eq_refl) in Cd. injection Cd as <- _. right. intros [Z|Z]; discriminate. }
      destruct Dis as [[-> ->]|Dis].
      * apply WS_asleep; cbn [set_in set_base y_base y_enc y_in y_ways]; auto; rewrite acts3_snoc; [now rewrite A1|now rewrite A2].
      * apply WS_never; [exact Dis|now rewrite !acts3_snoc, A1, A2|now rewrite acts3_snoc, A1].
    + assert (D : dyn3_did y (H3Begin p) = carry_on y y (openings y) [H3Begin p]) by (unfold dyn3_did; now rewrite Li, Al). rewrite Fd, D, Ca. destruct (conn3_did (y_base y) (H3Begin p)) as [c' a] eqn:Cd. cbn [fst snd] in *. subst a.
      assert (Sv : c_server (y_base y) = c_server c0) by now rewrite Ec. rewrite Sv in *. set (m := follow (y_in y) (m_lanes (c_in c'))). set (y1 := set_in (set_base y c') m).
      assert (Sc : c_server c' = c_server c0) by exact (runs_server _ _ _ Op R1). destruct (uni_apart (c_server c0)) as (U1 & U2 & U3).
      assert (He : writes y1 (hello (c_server c0) ++ rest) = writes y1 rest).
      { assert (S1 : c_server (y_base y1) = c_server c0) by exact Sc. clearbody y1. unfold hello. cbn [app writes].
        assert (E1 : write1 y1 (H3Send (my_control (c_server c0)) my_hello false) = (y1,[])). { unfold write1. rewrite S1, (proj2 (Nat.eqb_neq _ _) U1), Nat.eqb_refl. now replace (bytes_eqb my_hello my_hello) with true by (symmetry; now apply bytes_eqb_eq). }
        assert (E2 : write1 y1 (H3Send (my_decoder (c_server c0)) (vint 3) false) = (y1,[])) by (unfold write1; now rewrite S1, Nat.eqb_refl).
        rewrite E1, E2. now destruct (writes y1 rest). }
      rewrite He. destruct (writes y1 rest) as [y2 o] eqn:Wr. cbn [fst snd].
      destruct (follow_log (m_lanes (c_in c')) (y_in y)) as (ys & G). fold m in G.
      assert (W1 : wrote (c_server c0) room wait (events3 T ++ [H3Begin p]) (y_enc y1) (m_log m) (openings y ++ report_out y m) (hello (c_server c0)) []).
      { cbn [y1 set_in set_base y_enc]. rewrite En. pose proof (openings_wrote y (events3 T ++ [H3Begin p]) Sv Rm Wt) as W. unfold report_out. rewrite G, skipn_app, skipn_all, Nat.sub_diag, Lg. cbn [skipn app]. rewrite Sv. destruct (flat_map write_feedback (reports ys)) as [|b x] eqn:Z.
        - rewrite app_nil_r. destruct W as [Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8]. constructor; auto. now rewrite Z.
        - rewrite <- (app_nil_r (@nil deed)). apply wrote_own with (enc := None) (xs := []); auto.
          + intros cap L. exists cap. auto.
          + now rewrite (proj2 (Nat.eqb_neq _ _) U3).
          + rewrite Nat.eqb_refl, Z. reflexivity. }
      destruct (writes_wrote (c_server c0) room wait _ (m_log m) rest y1 _ _ _ _ _ Sc W1 Nr Wr) as (l' & W2 & Hl). pose proof (writes_same _ _ _ _ Wr) as E2.
      apply WS_awake with (openings y ++ report_out y m ++ o) [] ([] ++ l') (events3 T ++ [H3Begin p]) [].
      * rewrite E2. cbn [set_enc y1 set_in set_base y_base]. pose proof (coursed _ _ _ Op R1) as Co. intros Z. destruct (live_alive _ _ _ Op R1 (or_introl Z)) as [[[Z1 _] _]|(_ & Z1 & _)]; [|congruence]. unfold acts3 in Z1, A2, Ea. rewrite flat_map_app, A2, Ea in Z1. discriminate Z1.
      * now rewrite acts3_snoc, A1, app_nil_r.
      * rewrite events3_snoc, acts3_snoc, A2. cbn [app] in W2 |- *. rewrite E2 in *. cbn [set_enc y1 set_in set_base y_enc y_in] in *. rewrite <- app_assoc in W2. exact W2.
      * now rewrite events3_snoc, app_nil_r.
      * auto.
      * constructor; [|rewrite E2; change (y_ways (set_enc y1 (y_enc y2))) with (y_ways y); rewrite Wy; intros i j b c1 []|rewrite E2; change (y_ways (set_enc y1 (y_enc y2))) with (y_ways y); rewrite Wy; intros i j b c1 []|intros _; exact Hl|intros id b J; apply feedback_in in J; rewrite E2 in J; change (y_ways (set_enc y1 (y_enc y2))) with (y_ways y) in J; rewrite Wy in J; destruct J]. intros X. exfalso. apply X.
        assert (Q : forall acts y y' o, writes y acts = (y',o) -> y_enc y = None -> y_enc y' = None).
        { clear. induction acts as [|a acts IH]; intros y y' o; cbn [writes]; [now intros [= <- _]|]. destruct (write1 y a) as [y1 b] eqn:E. destruct (writes y1 acts) as [y2 d] eqn:G. intros [= <- _] En. apply (IH _ _ _ G). unfold write1 in E. rewrite En in E. destruct a; try (injection E as <- _; exact En). destruct (_ =? _); [injection E as <- _; exact En|]. destruct (_ =? _); injection E as <- _; exact En. }
        exact (Q _ _ _ _ Wr En).
      * now left.
  - destruct (Ov L) as [-> ->]. cbn [fst snd fed]. rewrite app_nil_r. apply WS_never; [exact L|now rewrite acts3_snoc, app_nil_r|now rewrite acts3_snoc, app_nil_r].
  - destruct (c_life (y_base y)) as [| | |w] eqn:Lf; [congruence| | |].
    + assert (Lv : live (y_base y)) by now right. assert (E : y_base y = c) by (destruct B as [E|(_ & w & E)]; [exact E|rewrite E in Lf; discriminate]). subst c. assert (tail = []) as -> by (destruct Tl as [->|(w & X & _)]; [reflexivity|discriminate]). rewrite app_nil_r in A0. pose proof (runs_server _ _ _ Op R) as Sv.
      unfold dyn3_did, given in *. rewrite Lf in *. destruct (inlet y e) as [w|y1 pre inn] eqn:In_.
      * unfold ends3 in *. cbn [fst snd fed] in *. rewrite app_nil_r. assert (late = []) as -> by auto. apply WS_awake with A (lost (y_base y) ++ [H3Close (code3 w)]) l Ev [e]; cbn [set_base y_base y_enc y_in with_life c_life]; [discriminate|now rewrite acts3_snoc, A0|rewrite events3_snoc; now apply wrote_more|now rewrite events3_snoc, Ee, app_nil_r|intros [Z|Z]; discriminate|destruct K as [K1 K2 K3 K4 K5]; now constructor|]. right. exists w. split; [reflexivity|]. unfold lost. reflexivity.
      * assert (late = []) as -> by auto. rewrite app_nil_r in Ee. subst Ev. destruct (inlet_well _ _ _ _ _ _ _ _ _ Sv (re_heeds _ _ (Rd Lv)) K W _ _ _ _ In_) as (l1 & W1 & K1 & G1). destruct (inlet_base _ _ _ _ _ In_) as (Eb & _).
        pose proof (carry_wrote y y1 pre inn _ t A _ Sv Eb R ltac:(congruence) W1 K1 G1) as X. destruct (carry_on y y1 pre inn) as [y2 out]. cbn [fst snd] in *. destruct X as (l2 & W2 & K2 & L2). apply WS_awake with (A ++ out) [] l2 (events3 T ++ [e]) []; [exact L2|now rewrite acts3_snoc, A0, app_nil_r|now rewrite events3_snoc|now rewrite events3_snoc, app_nil_r|auto|exact K2|now left].
    + destruct (Ov ltac:(intros [Z|Z]; congruence)) as [Oa Ob]. rewrite Ob in *. rewrite Oa in *. cbn [fst snd fed] in *. rewrite app_nil_r. apply WS_awake with A tail l Ev (late ++ [e]); [congruence|now rewrite acts3_snoc, app_nil_r|rewrite events3_snoc; now apply wrote_more|now rewrite events3_snoc, Ee, app_assoc|intros [Z|Z]; congruence|exact K|]. rewrite Lf. exact Tl.
    + destruct (Ov ltac:(intros [Z|Z]; congruence)) as [Oa Ob]. rewrite Ob in *. rewrite Oa in *. cbn [fst snd fed] in *. rewrite app_nil_r. apply WS_awake with A tail l Ev (late ++ [e]); [congruence|now rewrite acts3_snoc, app_nil_r|rewrite events3_snoc; now apply wrote_more|now rewrite events3_snoc, Ee, app_assoc|intros [Z|Z]; congruence|exact K|]. rewrite Lf. exact Tl.
Qed.
End Runs.
