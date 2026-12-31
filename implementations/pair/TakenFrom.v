(** * IV1330-IV1334 (file TakenFrom): what the value of each octet that the
      proxy writes was taken from

    [ConnDrawn.drawn] is what is put on record: all that went out of the
    buffers of the server connections in one step.  Here it is said, without
    that record, which octets of a buffer the value of each octet written was
    taken from.  Neither [drawn] nor [p_src] occurs in the definitions, nor
    how far the buffer was used; they go by the positions at which the
    parsers of nginx found things ([SpecStatusLine], [SpecHeader],
    [SpecChunked]) and by the way in which the text is put together:

    - [Copy q]: the octet at [q] was copied;
    - [Among qs]: the value was made out of octets at [qs]: the length that
      nginx reads from a Content-Length and writes again, and the fields that
      nginx writes or rewrites itself (Server, Date, Location, Refresh,
      Last-Modified), for which the model leaves the value open.  Of those
      any octet of the head is allowed, which may be more than was so;
    - [Own]: nothing upstream gave the value: the words and the framing that
      nginx writes by itself.  This says that there was no source.  It does
      not stand for a source that is not known.

    An octet that only decided how much was read, such as one of a size line,
    is not a source of a value.

    - [plain_head], [ann_head_all], [eat_ann]: the texts are the very ones of
      the model, octet for octet, and each head and each body has such an
      account;
    - [wrote_all] (IV1330): each step of the proxy has one, of all that it
      writes; [wrote_text] (IV1331): and an account is of nothing else;
    - [wrote_copy] (IV1332): a copied octet is the one that lies there, and
      it had come before the step;
    - [wrote_in] (IV1333): whatever a value was taken from is in [drawn];
    - [body_copied] (IV1334): of a body, an octet without a source is one of
      the chunked framing.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From compcert Require Import lib.Integers.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxOrigin NgxFacts.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyOctets.
From DMNgxProxy Require NgxProxyLife.
From DMJoint Require RespHead.
From IVPair Require Import ConnDrawn.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** Octets with what they were taken from *)
Inductive from := Own | Copy (q : nat) | Among (qs : list nat).
Definition srcs (f : from) : list nat := match f with Own => [] | Copy q => [q] | Among qs => qs end.
Definition atext : Type := list (byte * from).
Definition plain (t : atext) : bytes := map fst t.
Definition zo (z : Z) : byte := match Byte.of_nat (Z.to_nat z) with Some b => b | None => x00 end.
Definition own_ (x : bytes) : atext := map (fun b => (b, Own)) x.
Definition among_ (qs : list nat) (x : bytes) : atext := map (fun b => (b, Among qs)) x.
(** At most [n] octets of [w] from [a] on. *)
Definition cut_ (w : list Z) (a n : nat) : atext := map (fun q => (zo (nth q w 0%Z), Copy q)) (seq a (Nat.min n (length w - a))).
(** All sources lie below [n]; and what is copied is what lies there. *)
Definition Below (n : nat) (t : atext) : Prop := Forall (fun x => forall q, In q (srcs (snd x)) -> q < n) t.
Definition Faithful (w : list Z) (t : atext) : Prop := Forall (fun x => forall q, snd x = Copy q -> exists z, nth_error w q = Some z /\ zo z = fst x) t.
Lemma plain_app a b : plain (a ++ b) = plain a ++ plain b. Proof. apply map_app. Qed.
Lemma plain_own x : plain (own_ x) = x. Proof. unfold plain, own_. rewrite map_map. apply map_id. Qed.
Lemma own_len x : length (own_ x) = length x. Proof. apply length_map. Qed.
Lemma plain_among qs x : plain (among_ qs x) = x. Proof. unfold plain, among_. rewrite map_map. apply map_id. Qed.
Lemma skip_one (w : list Z) : forall a, a < length w -> skipn a w = nth a w 0%Z :: skipn (S a) w.
Proof. induction w as [|z w IH]; intros a L; [cbn in L; lia|]. destruct a as [|a]; [reflexivity|]. cbn in L. exact (IH a ltac:(lia)). Qed.
Lemma seq_take (w : list Z) : forall n a, map (fun q => nth q w 0%Z) (seq a (Nat.min n (length w - a))) = firstn n (skipn a w).
Proof.
  induction n as [|n IH]; intros a; [reflexivity|]. destruct (Nat.lt_ge_cases a (length w)) as [L|L]; [|rewrite skipn_all2 by lia; replace (length w - a) with 0 by lia; rewrite Nat.min_0_r; reflexivity].
  replace (Nat.min (S n) (length w - a)) with (S (Nat.min n (length w - S a))) by lia. cbn [seq map]. rewrite IH, (skip_one w a L). reflexivity.
Qed.
Lemma plain_cut w a n : plain (cut_ w a n) = zoct (firstn n (skipn a w)).
Proof. unfold plain, cut_, zoct. rewrite map_map, <- seq_take, map_map. reflexivity. Qed.
Lemma below_own n x : Below n (own_ x). Proof. apply Forall_map, Forall_forall. intros b _ q []. Qed.
Lemma below_among n qs x : (forall q, In q qs -> q < n) -> Below n (among_ qs x). Proof. intros H. apply Forall_map, Forall_forall. intros b _. exact H. Qed.
Lemma below_cut n w a k : a + k <= n -> Below n (cut_ w a k).
Proof. intros H. apply Forall_map, Forall_forall. intros q I r [<-|[]]. apply in_seq in I. lia. Qed.
Lemma below_app n s t : Below n s -> Below n t -> Below n (s ++ t). Proof. intros A B. apply Forall_app. auto. Qed.
Lemma faith_own w x : Faithful w (own_ x). Proof. apply Forall_map, Forall_forall. intros b _ q [=]. Qed.
Lemma faith_among w qs x : Faithful w (among_ qs x). Proof. apply Forall_map, Forall_forall. intros b _ q [=]. Qed.
Lemma faith_cut w a k : Faithful w (cut_ w a k).
Proof. apply Forall_map, Forall_forall. intros q I r [= <-]. apply in_seq in I. exists (nth q w 0%Z). split; [apply nth_error_nth'; lia|reflexivity]. Qed.
Lemma faith_app w s t : Faithful w s -> Faithful w t -> Faithful w (s ++ t). Proof. intros A B. apply Forall_app. auto. Qed.

(** ** Where the parsers found the parts of a head *)
Record spot := Spot { sp_n : nat; sp_nl : nat; sp_v : nat; sp_vl : nat }.
Fixpoint spots (fuel : nat) (w : list Z) (pos : Z) : list spot := match fuel with O => [] | S fuel =>
  match HL.parse true true w pos HL.fresh with
  | HL.ODone k m => match HL.hns m, HL.hne m, HL.hvs m, HL.hve m with
      | Some a, Some e, Some v, Some t => Spot (Z.to_nat a) (Z.to_nat (e - a)) (Z.to_nat v) (Z.to_nat (t - v)) :: spots fuel w (k + 1) | _, _, _, _ => [] end
  | _ => [] end end.
Definition line_of (w : list Z) (s : spot) : zline := (firstn (sp_nl s) (skipn (sp_n s) w), firstn (sp_vl s) (skipn (sp_v s) w)).
Definition Spot_in (n : nat) (s : spot) : Prop := sp_n s + sp_nl s <= n /\ sp_v s + sp_vl s <= n.
Record places := Places { pl_a : nat; pl_n : nat; pl_fs : list spot }.
Definition head_at (w : list Z) : option places := let r := SL.parse w 0 (SL.St SL.SStart 1 1 0 0 None None None) in
  match SL.r_pos r, SL.r_start r, SL.r_end r with Some p, Some a, Some e => Some (Places (Z.to_nat a) (Z.to_nat (e - a)) (spots (S (length w)) w p)) | _, _, _ => None end.
Lemma spots_ok w : forall f pos fs gs n, (0 <= pos)%Z -> read_lines f w pos fs = LAll gs n -> (pos <= n)%Z /\ gs = fs ++ map (line_of w) (spots f w pos) /\ Forall (Spot_in (Z.to_nat n)) (spots f w pos).
Proof.
  induction f as [|f IH]; intros pos fs gs n K E; [discriminate E|]. cbn [read_lines spots] in *. pose proof (RespHead.parse_more w [] pos K) as P.
  destruct (HL.parse true true w pos HL.fresh) as [m|k m|k m|m]; try discriminate E.
  - destruct P as (_ & [P1 P2 P3 P4] & Pk). destruct (HL.hns m) as [a|]; [|discriminate E]. destruct (HL.hne m) as [e|]; [|discriminate E]. destruct (HL.hvs m) as [v|]; [|discriminate E]. destruct (HL.hve m) as [t|]; [|discriminate E]. cbn in P1, P2, P3, P4.
    destruct (IH (k + 1)%Z _ gs n ltac:(lia) E) as (L & -> & F). split; [lia|]. split; [cbn [map]; rewrite <- app_assoc; reflexivity|]. constructor; [|exact F]. unfold Spot_in. cbn. lia.
  - injection E as <- <-. split; [lia|]. split; [symmetry; apply app_nil_r|constructor].
Qed.
Lemma status_ptrs l : forall k s0 s, (SL.min_pos (SL.s_q s) <= k)%Z -> (0 <= k)%Z -> SL.ptrs_ok k s0 s -> match SL.run k l s with SL.ODone j s' => SL.ptrs_ok (j + 1) s0 s' | _ => True end.
Proof.
  assert (More : forall n m s0 s, (n <= m)%Z -> SL.ptrs_ok n s0 s -> SL.ptrs_ok m s0 s) by (intros n m s0 s L ([A|(a & A & A')] & [B|(b & B & B')] & [C|(c & C & C')]); (split; [|split]); auto; right; eexists; (split; [eassumption|lia])).
  induction l as [|c l IH]; intros k s0 s M K P; cbn [SL.run]; [exact Logic.I|]. pose proof (SL.step_ptrs (k + 1) k s0 s c M ltac:(lia) (More k (k + 1)%Z _ _ ltac:(lia) P)) as Q.
  destruct (SL.step k s c) as [s'|s'|s'] eqn:E; [|exact Q|exact Logic.I]. apply IH; [exact (SL.step_min _ _ _ _ M E)|lia|exact Q].
Qed.
Lemma head_at_ok w h : read_head w = Some h -> exists l, head_at w = Some l /\ uh_line h = firstn (pl_n l) (skipn (pl_a l) w) /\ pl_a l + pl_n l <= uh_len h /\ uh_fs h = map (line_of w) (pl_fs l) /\ Forall (Spot_in (uh_len h)) (pl_fs l).
Proof.
  unfold read_head, head_at. fold RespHead.st_ini. cbv zeta. generalize (S (length w)). intros fl. destruct (SL.r_rc (SL.parse w 0 RespHead.st_ini) =? 0)%Z eqn:Rc; [|discriminate]. apply Z.eqb_eq in Rc.
  unfold SL.parse in *. cbn [Z.to_nat skipn] in *. pose proof (status_ptrs w 0 RespHead.st_ini RespHead.st_ini ltac:(cbn; lia) ltac:(lia) (conj (or_introl eq_refl) (conj (or_introl eq_refl) (or_introl eq_refl)))) as Pt. pose proof (SL.run_pos 0 w RespHead.st_ini) as Po.
  destruct (SL.run 0 w RespHead.st_ini) as [k s|k s|s]; cbn in Rc; try discriminate Rc. cbn. unfold SL.r_start, SL.r_end. cbn. destruct Pt as (P1 & P2 & _).
  assert (P2' : exists e, match SL.s_end s with Some e => Some e | None => Some k end = Some e /\ (0 <= e < k + 1)%Z) by (destruct P2 as [->|(e & -> & E1)]; cbn; [exists k; split; [reflexivity|lia]|exists e; auto]). destruct P2' as (e & -> & E1).
  destruct (SL.s_start s) as [a|]; [|discriminate]. cbn in P1. destruct P1 as [P1|(a' & [= <-] & A1 & A2)]; [discriminate P1|].
  match goal with |- context [read_lines ?f w ?p []] => destruct (read_lines f w p []) as [| |fs n] eqn:El; try discriminate; intros [= <-]; destruct (spots_ok w f p [] fs n ltac:(lia) El) as (L & -> & F) end.
  eexists. split; [reflexivity|]. cbn [pl_a pl_n pl_fs uh_line uh_len uh_fs]. split; [reflexivity|]. split; [lia|]. split; [reflexivity|exact F].
Qed.

(** ** The head to the client *)
Definition colon_ : bytes := [COLON; SP].
Section HEAD.
Variables (w : list Z) (n : nat) (l : places).      (* the buffer, the length of the head in it, its places *)
Inductive ann_field : field -> atext -> Prop :=
| AfLine s f : In s (pl_fs l) -> f = (zoct (fst (line_of w s)), zoct (snd (line_of w s))) -> ~ In (lower (fst f)) hidden_names ->
    ann_field f (cut_ w (sp_n s) (sp_nl s) ++ own_ colon_ ++ cut_ w (sp_v s) (sp_vl s) ++ own_ CRLF_b)
| AfOwn f : In (lower (fst f)) own_names -> field_ok f = true -> ann_field f (among_ (seq 0 n) (field_line f)).
Inductive ann_fields : list field -> atext -> Prop :=
| AfNil : ann_fields [] [] | AfCons f t fs ts : ann_field f t -> ann_fields fs ts -> ann_fields (f :: fs) (t ++ ts).
(** Content-Length, or the coding. *)
Inductive ann_frame (d : deci) : list field -> atext -> Prop :=
| AnOwn fr : de_len d = None -> ann_frame d fr (own_ (flat_map field_line fr))
| AnLen s z : de_len d = Some z -> In s (pl_fs l) -> PR.zl_eqb (HI.key (line_of w s)) (zs n_cl) = true -> z = HP.spec_atoof (map Byte.repr (snd (line_of w s))) ->
    ann_frame d [(n_length, zoct (PR.dec z))] (own_ (n_length ++ colon_) ++ among_ (seq (sp_v s) (sp_vl s)) (zoct (PR.dec z)) ++ own_ CRLF_b).
Inductive ann_head (d : deci) (pre fr mid post : list field) (keep : bool) : atext -> Prop :=
| AnHead t1 t2 t3 t4 : ann_fields pre t1 -> ann_frame d fr t2 -> ann_fields mid t3 -> ann_fields post t4 ->
    ann_head d pre fr mid post keep (own_ [x48; x54; x54; x50; x2f; x31; x2e; x31; x20] ++ cut_ w (pl_a l) (pl_n l) ++ own_ [x0d; x0a] ++ t1 ++ t2 ++ t3 ++ own_ (field_line (n_connection, if keep then v_keep else v_close)) ++ t4 ++ own_ [x0d; x0a]).
Lemma line_text f : field_line f = fst f ++ colon_ ++ snd f ++ CRLF_b. Proof. reflexivity. Qed.
Lemma plain_field f t : ann_field f t -> plain t = field_line f.
Proof. intros [s g _ -> _|g _ _]; [|apply plain_among]. rewrite !plain_app, !plain_own, !plain_cut, line_text. reflexivity. Qed.
Lemma plain_fields fs t : ann_fields fs t -> plain t = flat_map field_line fs.
Proof. induction 1 as [|f t fs ts A _ IH]; [reflexivity|]. rewrite plain_app, IH, (plain_field _ _ A). reflexivity. Qed.
Lemma plain_frame d fr t : ann_frame d fr t -> plain t = flat_map field_line fr.
Proof. intros [g _|s z _ _ _ _]; [apply plain_own|]. rewrite !plain_app, !plain_own, plain_among. cbn [flat_map]. rewrite line_text, app_nil_r, <- !app_assoc. reflexivity. Qed.
Hypothesis Fw : Forall (Spot_in n) (pl_fs l).
Lemma good_field f t : ann_field f t -> Below n t /\ Faithful w t.
Proof.
  intros [s g I _ _|g _ _].
  - destruct (proj1 (Forall_forall _ _) Fw _ I) as (A & B). split; [repeat apply below_app; auto using below_own, below_cut|repeat apply faith_app; auto using faith_own, faith_cut].
  - split; [apply below_among; intros q I; apply in_seq in I; lia|apply faith_among].
Qed.
Lemma good_fields fs t : ann_fields fs t -> Below n t /\ Faithful w t.
Proof. induction 1 as [|f t fs ts A _ [B C]]; [split; constructor|]. destruct (good_field _ _ A). split; [now apply below_app|now apply faith_app]. Qed.
Lemma good_frame d fr t : ann_frame d fr t -> Below n t /\ Faithful w t.
Proof.
  intros [g _|s z _ I _ _]; [split; [apply below_own|apply faith_own]|]. destruct (proj1 (Forall_forall _ _) Fw _ I) as (_ & B). split; [apply below_app; [apply below_own|]; apply below_app; [|apply below_own]; apply below_among; intros q J; apply in_seq in J; lia|].
  apply faith_app; [apply faith_own|]. apply faith_app; [apply faith_among|apply faith_own].
Qed.
Lemma good_head d pre fr mid post keep t : pl_a l + pl_n l <= n -> ann_head d pre fr mid post keep t -> Below n t /\ Faithful w t.
Proof.
  intros L [t1 t2 t3 t4 A1 A2 A3 A4]. destruct (good_fields _ _ A1), (good_frame _ _ _ A2), (good_fields _ _ A3), (good_fields _ _ A4).
  split; [repeat apply below_app; auto using below_own, below_cut|repeat apply faith_app; auto using faith_own, faith_cut].
Qed.
End HEAD.
Theorem plain_head w h l d pre fr mid post keep t : uh_line h = firstn (pl_n l) (skipn (pl_a l) w) -> ann_head w (uh_len h) l d pre fr mid post keep t -> plain t = down_head h pre fr mid post keep.
Proof.
  intros E [t1 t2 t3 t4 A1 A2 A3 A4]. rewrite !plain_app, !plain_own, plain_cut, <- E, (plain_fields _ _ _ _ _ A1), (plain_fields _ _ _ _ _ A3), (plain_fields _ _ _ _ _ A4), (plain_frame _ _ _ _ _ A2).
  unfold down_head. rewrite !flat_map_app, <- !app_assoc. cbn [flat_map]. rewrite app_nil_r. reflexivity.
Qed.
Lemma decide_len fs : forall d d' z, decide_all d fs = Some d' -> de_len d' = Some z -> de_len d = Some z \/ exists f, In f fs /\ PR.zl_eqb (HI.key f) (zs n_cl) = true /\ z = HP.spec_atoof (map Byte.repr (snd f)).
Proof.
  induction fs as [|f fs IH]; intros d d' z E Z; cbn [decide_all] in E; [injection E as <-; auto|]. destruct (decide_one d f) as [d1|] eqn:O; [|discriminate E].
  destruct (IH _ _ _ E Z) as [Z1|(g & I & G)]; [|right; exists g; split; [now right|exact G]]. unfold decide_one in O. cbv zeta in O.
  destruct (PR.zl_eqb (HI.key f) (zs n_cl)) eqn:K; [destruct (_ || _) in O; [discriminate O|]; injection O as <-; injection Z1 as <-; right; exists f; split; [now left|auto]|]. left.
  destruct (PR.zl_eqb (HI.key f) (zs n_te)); [destruct (_ || _) in O; [discriminate O|]; injection O as <-; discriminate Z1|]. destruct (PR.zl_eqb (HI.key f) (zs n_co)); injection O as <-; exact Z1.
Qed.
Lemma ann_fields_all w n l h fs : uh_fs h = map (line_of w) (pl_fs l) -> Forall (relayed (uh_fs h)) fs -> exists t, ann_fields w n l fs t.
Proof.
  intros E. induction 1 as [|f fs R _ (ts & IH)]; [exists []; constructor|]. destruct R as [(u & I & -> & N)|(I & O)].
  - rewrite E in I. apply in_map_iff in I as (s & <- & I). eexists. constructor; [eapply AfLine; [exact I|reflexivity|exact N]|exact IH].
  - eexists. constructor; [exact (AfOwn _ _ _ _ I O)|exact IH].
Qed.
Theorem ann_head_all w h l hd ver d c fr mk pre mid post keep : uh_fs h = map (line_of w) (pl_fs l) -> decide_head h = Some d -> down_code hd (uh_code h) ver d = (c, fr, mk) -> Forall (relayed (uh_fs h)) (pre ++ mid ++ post) ->
  exists t, ann_head w (uh_len h) l d pre fr mid post keep t.
Proof.
  intros E D C R. apply Forall_app in R as (R1 & R). apply Forall_app in R as (R2 & R3). destruct (ann_fields_all w (uh_len h) l h _ E R1) as (t1 & A1), (ann_fields_all w (uh_len h) l h _ E R2) as (t3 & A3), (ann_fields_all w (uh_len h) l h _ E R3) as (t4 & A4).
  assert (A2 : exists t2, ann_frame w l d fr t2); [|destruct A2 as (t2 & A2); eexists; econstructor; eassumption]. unfold down_code in C. destruct (de_len d) as [z|] eqn:Z; [|eexists; exact (AnOwn _ _ _ _ Z)]. injection C as <- <- <-.
  destruct (decide_len _ _ _ _ D Z) as [X|(f & I & K & Ez)]; [discriminate X|]. rewrite E in I. apply in_map_iff in I as (s & <- & I). eexists. exact (AnLen _ _ _ _ _ Z I K Ez).
Qed.

(** ** The body *)
(** [eat], with the places. *)
Inductive eat_from : frame -> list Z -> nat -> atext -> frame -> Prop :=
| EfLen n x y : x <> [] -> (Z.of_nat (length x) <= n)%Z -> eat_from (FLen n) (x ++ y) (length x) (cut_ (x ++ y) 0 (length x)) (FLen (n - Z.of_nat (length x)))
| EfEnd x y : x <> [] -> eat_from FEnd (x ++ y) (length x) (cut_ (x ++ y) 0 (length x)) FEnd
| EfChunk q sz a k q' sz' : CK.run false 0 a (CK.adjust q sz) sz = CK.OEnd CK.NGX_OK k q' sz' -> (sz' <= CK.MAXOFF - 9)%Z ->
    let m := Nat.min (Z.to_nat sz') (length a - Z.to_nat k) in eat_from (FChunk q sz) a (Z.to_nat k + m) (cut_ a (Z.to_nat k) m) (FChunk q' (sz' - Z.of_nat m))
| EfMore q sz a k q' sz' : a <> [] -> CK.run false 0 a (CK.adjust q sz) sz = CK.OEnd CK.NGX_AGAIN k q' sz' -> (sz' <= CK.MAXOFF - 9)%Z -> eat_from (FChunk q sz) a (Z.to_nat k) [] (FChunk q' sz')
| EfDone q sz a k sz' : CK.run false 0 a (CK.adjust q sz) sz = CK.ODone k sz' -> eat_from (FChunk q sz) a (Z.to_nat (k + 1)) [] (FLen 0).
Theorem eat_ann f a m y f' : eat f a m y f' <-> exists t, eat_from f a m t f' /\ plain t = y.
Proof.
  assert (F0 : forall x z : list Z, firstn (length x) (x ++ z) = x) by (intros x z; rewrite firstn_app, firstn_all, Nat.sub_diag; apply app_nil_r). split.
  - intros H. destruct H; eexists; (split; [econstructor; eassumption|]); try reflexivity; rewrite plain_cut; cbn [skipn]; rewrite ?F0; reflexivity.
  - intros (t & H & <-). destruct H; rewrite ?plain_cut; cbn [skipn]; rewrite ?F0; econstructor; eassumption.
Qed.
Lemma good_body f a m t f' : eat_from f a m t f' -> Below m t /\ Faithful a t.
Proof. intros H. destruct H; (split; [try apply below_cut; try lia; constructor|first [apply faith_cut|constructor]]). Qed.
Lemma body_copy f a m t f' : eat_from f a m t f' -> Forall (fun x => exists q, snd x = Copy q) t.
Proof. intros H. destruct H; try exact (Forall_nil _); apply Forall_map, Forall_forall; intros r _; eexists; reflexivity. Qed.
(** The chunked framing of nginx's own. *)
Definition ann_dress (c : coding) (t : atext) : atext := match c, t with Plain, _ => t | Chunks, [] => [] | Chunks, _ => own_ (zoct (hex_aux 16 (Z.of_nat (length t)) []) ++ [x0d; x0a]) ++ t ++ own_ [x0d; x0a] end.
Lemma plain_dress c t : plain (ann_dress c t) = dress c (plain t).
Proof. destruct c; [reflexivity|]. destruct t as [|x t]; [reflexivity|]. unfold ann_dress. rewrite !plain_app, !plain_own, <- app_assoc. unfold plain, dress. cbn [map]. rewrite <- (length_map fst (x :: t)). reflexivity. Qed.
Lemma good_dress n w c t : Below n t /\ Faithful w t -> Below n (ann_dress c t) /\ Faithful w (ann_dress c t).
Proof. intros [B F]. destruct c; [auto|]. destruct t as [|x t]; [auto|]. unfold ann_dress. split; [repeat apply below_app; auto using below_own|repeat apply faith_app; auto using faith_own]. Qed.

(** ** One step *)
Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).
Local Abbreviation Prun := (prun cd host).
Local Abbreviation octs n := (texts (s_resp n)).
(** [wrote p p' k b t]: in the step from [p] to [p'] the text [t] was made.
    Its places count from octet [b] of what came on connection [k]. *)
Inductive wrote : pst -> pst -> nat -> nat -> atext -> Prop :=
| WHead n n' cs sr no x p k ca u h l d m o lo c fr mk pre mid post rs ph sr' t : nth_error cs k = Some u -> read_head (there u) = Some h -> head_at (there u) = Some l -> decide_head h = Some d ->
    s_cur n = Some o -> Meth (o_c o) m -> LineShown (c_rq (o_c o)) lo -> down_code (is_head m) (uh_code h) (lo_version lo) d = (c, fr, mk) ->
    ann_head (there u) (uh_len h) l d pre fr mid post (o_keep o) t -> answer (plain t) [] (negb (over (up_frame (is_head m) (uh_code h) d))) n n' ->
    wrote (P n cs (Some (Tx no x p (THead k ca))) sr) (P n' (setn k (reads u (uh_len h) rs) cs) (Some (Tx no x p ph)) sr') k (u_used u) t
| WData n n' cs sr no x p k f c cl u m t f' rs ph sr' : nth_error cs k = Some u -> eat_from f (there u) m t f' ->
    (let z := dress c (plain t) ++ (if over f' then closing c else []) in if over f' then piece z Whole n n' else (z = [] /\ n' = n) \/ (z <> [] /\ piece z Open n n')) ->
    wrote (P n cs (Some (Tx no x p (TBody k f c cl))) sr) (P n' (setn k (reads u m rs) cs) (Some (Tx no x p ph)) sr') k (u_used u) (ann_dress c t ++ own_ (if over f' then closing c else []))
| WEnd n n' cs sr no x p k c cl cs' sr' : piece (closing c) Whole n n' -> wrote (P n cs (Some (Tx no x p (TBody k FEnd c cl))) sr) (P n' cs' None sr') k 0 (own_ (closing c))
(* nginx's own: an error page, an interim 100 *)
| WOwn n n' cs t sr cs' t' sr' x : own n n' \/ side cd n n' -> octs n' = octs n ++ x -> wrote (P n cs t sr) (P n' cs' t' sr') 0 0 (own_ x)
| WNone n n' cs t sr cs' t' sr' : octs n' = octs n -> wrote (P n cs t sr) (P n' cs' t' sr') 0 0 [].

(** *** Each step has such an account, of all that it writes *)
Lemma answer_text h u n n' : answer h [] u n n' -> octs n' = octs n ++ h.
Proof. intros A. destruct A. cbn [s_resp]. rewrite texts_app. f_equal. unfold texts. cbn. rewrite !app_nil_r. reflexivity. Qed.
Lemma piece_text x u n n' : piece x u n n' -> octs n' = octs n ++ x.
Proof. intros A. destruct A. cbn [s_resp]. rewrite !texts_app, <- app_assoc. f_equal. unfold texts. cbn. rewrite !app_nil_r. reflexivity. Qed.
Lemma own_text n n' : own n n' -> exists x, octs n' = octs n ++ x.
Proof. intros (h & b & m & r & A & _). destruct A. cbn [s_resp]. rewrite texts_app. eauto. Qed.
Lemma side_text n n' : side cd n n' -> exists x, octs n' = octs n ++ x.
Proof. intros A. destruct A; cbn [s_resp]; rewrite ?texts_app; eauto; exists []; symmetry; apply app_nil_r. Qed.
(** IV1330 *)
Theorem wrote_all p p' : Pstep p p' -> exists k b t, wrote p p' k b t.
Proof.
  intros S. pose proof S as S0. destruct S;
    try (match goal with O : own _ _ |- _ => destruct (own_text _ _ O) as (x0 & X0); eexists _, _, _; exact (WOwn _ _ _ _ _ _ _ _ _ (or_introl O) X0) end);
    try (match goal with O : side _ _ _ |- _ => destruct (side_text _ _ O) as (x0 & X0); eexists _, _, _; exact (WOwn _ _ _ _ _ _ _ _ _ (or_intror O) X0) end);
    try (eexists _, _, _; apply WNone; reflexivity).
  - (* the head *) destruct (head_at_ok _ _ H0) as (pl & Pl & El & _ & Ef & _). destruct (ann_head_all (there u) h pl _ _ _ _ _ _ pre mid post (o_keep o) Ef H3 H7 H9) as (t & T).
    eexists _, _, t. eapply WHead; try eassumption. rewrite (plain_head _ _ _ _ _ _ _ _ _ _ El T). exact H10.
  - (* the body *) apply eat_ann in H0 as (t & T & <-). eexists _, _, _. eapply WData; eassumption.
  - (* the end *) eexists _, _, _. eapply WEnd. eassumption.
  - (* cut *) eexists _, _, _. apply WNone. rewrite (piece_text _ _ _ _ H0). apply app_nil_r.
Qed.
(** IV1331 *)
Theorem wrote_text p p' k b t : wrote p p' k b t -> octs (p_n p') = octs (p_n p) ++ plain t.
Proof.
  intros W. destruct W; cbn [p_n].
  - eapply answer_text. eassumption.
  - rewrite plain_app, plain_own, plain_dress. cbv zeta in H1. destruct (over f').
    + exact (piece_text _ _ _ _ H1).
    + destruct H1 as [(-> & ->)|(_ & P)]; [symmetry; apply app_nil_r|exact (piece_text _ _ _ _ P)].
  - rewrite plain_own. eapply piece_text. eassumption.
  - rewrite plain_own. assumption.
  - rewrite app_nil_r. assumption.
Qed.
Lemma wrote_good p p' k b t : wrote p p' k b t -> t = [] \/ (exists x, t = own_ x) \/
  exists u m, nth_error (p_cs p) k = Some u /\ b = u_used u /\ used_at (p_cs p') k = b + m /\ Below m t /\ Faithful (there u) t.
Proof.
  intros W. destruct W; cbn [p_cs]; eauto.
  - right. right. exists u, (uh_len h). split; [assumption|]. split; [reflexivity|]. split; [rewrite (used_set _ _ _ _ _ H), Nat.eqb_refl; reflexivity|].
    destruct (head_at_ok _ _ H0) as (l' & El & _ & L & _ & F). rewrite H1 in El. injection El as <-. eapply good_head; eassumption.
  - right. right. exists u, m. split; [assumption|]. split; [reflexivity|]. split; [rewrite (used_set _ _ _ _ _ H), Nat.eqb_refl; reflexivity|].
    destruct (good_dress _ _ c _ (good_body _ _ _ _ _ H0)) as (B & F). split; [apply below_app; [exact B|apply below_own]|apply faith_app; [exact F|apply faith_own]].
Qed.
Lemma own_at x i b f : nth_error (own_ x) i = Some (b, f) -> f = Own.
Proof. intros E. apply nth_error_In in E. apply in_map_iff in E as (? & [= _ <-] & _). reflexivity. Qed.
(** IV1332 *)
Theorem wrote_copy p p' k b t i y q : wrote p p' k b t -> nth_error t i = Some (y, Copy q) -> exists u z, nth_error (p_cs p) k = Some u /\ nth_error (u_got u) (b + q) = Some z /\ zo z = y.
Proof.
  intros W E. destruct (wrote_good _ _ _ _ _ W) as [->|[(x & ->)|(u & m & U & -> & _ & _ & F)]]; [destruct i; discriminate E|discriminate (own_at _ _ _ _ E)|].
  destruct (proj1 (Forall_forall _ _) F _ (nth_error_In _ _ E) q eq_refl) as (z & Z & Zo). exists u, z. split; [exact U|]. split; [|exact Zo]. unfold there in Z. rewrite nth_error_skipn in Z. exact Z.
Qed.
(** IV1333 *)
Theorem wrote_in p p' k b t i y f q : wrote p p' k b t -> nth_error t i = Some (y, f) -> In q (srcs f) -> In (k, (tt, b + q)) (drawn p p').
Proof.
  intros W E I. apply in_drawn. destruct (wrote_good _ _ _ _ _ W) as [->|[(x & ->)|(u & m & U & -> & U' & B & _)]]; [destruct i; discriminate E|rewrite (own_at _ _ _ _ E) in I; destruct I|].
  rewrite (used_is _ _ _ U), U'. pose proof (proj1 (Forall_forall _ _) B _ (nth_error_In _ _ E) q I). lia.
Qed.
(** And it had come before the step. *)
Theorem wrote_came p p' k b t i y f q : Prun p -> Pstep p p' -> wrote p p' k b t -> nth_error t i = Some (y, f) -> In q (srcs f) -> exists u, nth_error (p_cs p) k = Some u /\ b + q < length (u_got u).
Proof.
  intros R S W E I. pose proof (wrote_in _ _ _ _ _ _ _ _ _ W E I) as D. destruct (wrote_good _ _ _ _ _ W) as [->|[(x & ->)|(u & m & U & -> & U' & B & _)]]; [destruct i; discriminate E|rewrite (own_at _ _ _ _ E) in I; destruct I|].
  exists u. split; [exact U|]. destruct (drawn_there _ _ _ _ _ _ _ R S D) as (u' & U1 & L). assert (G : length (u_got u') = length (u_got u)); [|lia].
  destruct W; cbn [p_cs] in *; try (match type of U1 with nth_error (setn _ (reads ?v _ _) _) _ = _ => assert (v = u) as -> by congruence; rewrite (setn_at _ _ _ _ U) in U1; injection U1 as <-; reflexivity end).
  - rewrite (own_at _ _ _ _ E) in I. destruct I.
  - rewrite (own_at _ _ _ _ E) in I. destruct I.
  - destruct i; discriminate E.
Qed.
(** The write is local to the step that adds the source. This also
    applies when the connections in p belong to a shared pool. *)
Lemma fresh_head p p' j u m : Pstep p p' ->
  ~ In (j, Some (u,m)) (p_src p) -> In (j, Some (u,m)) (p_src p') ->
  j = length (s_resp (p_n p)) /\
  exists b t, wrote p p' u b t /\ ((exists y q, nth_error t 9 = Some (y, Copy q)) \/ nth_error t 9 = Some (x0d, Own)).
Proof.
  intros S Old Is.
  destruct S; cbn [p_src p_n p_cs] in *; try (destruct (Old Is)); try (apply in_app_or in Is as [Is|[Is|[]]]; [destruct (Old Is)|try discriminate Is]).
  injection Is as Q1 Q2 Q3. split; [congruence|]. subst k. destruct (head_at_ok _ _ H0) as (pl & Pl & El & _ & Ef & _). destruct (ann_head_all (there u0) h pl _ _ _ _ _ _ pre mid post (o_keep o) Ef H3 H7 H9) as (t & T).
  exists (u_used u0), t. split; [eapply WHead; try eassumption; rewrite (plain_head _ _ _ _ _ _ _ _ _ _ El T); exact H10|].
  destruct T as [t1 t2 t3 t4 _ _ _ _]. rewrite nth_error_app2 by (rewrite own_len; cbn; lia). rewrite own_len. cbn [length Nat.sub]. destruct (cut_ (there u0) (pl_a pl) (pl_n pl)) as [|x1 r1] eqn:C; [right; reflexivity|left]. cbn.
  assert (Ix : In x1 (cut_ (there u0) (pl_a pl) (pl_n pl))) by (rewrite C; left; reflexivity). apply in_map_iff in Ix as (q & <- & _). eauto.
Qed.
(** Where a response begins that was made from one upstream, the first octet
    of its status line has a source.  So [wrote] is not about nothing.  (The
    other case is a status line with nothing behind the version, where a CR
    follows.) *)
Lemma head_sourced p p' j e u m : Prun p -> Pstep p p' -> nth_error (s_resp (p_n p)) j = None -> nth_error (s_resp (p_n p')) j = Some e -> In (j, Some (u, m)) (p_src p') ->
  exists b t, wrote p p' u b t /\ ((exists y q, nth_error t 9 = Some (y, Copy q)) \/ nth_error t 9 = Some (x0d, Own)).
Proof.
  intros R S N I Is. assert (Old : ~ In (j, Some (u, m)) (p_src p)) by (intros X; destruct (NgxProxyLife.so_of _ _ _ (proj1 (NgxProxyLife.px_src _ _ _ R)) _ _ _ X) as (e0 & _ & (E0 & _) & _); congruence).
  exact (proj2 (fresh_head _ _ _ _ _ S Old Is)).
Qed.
(** IV1334 *)
Theorem body_copied c t i y : nth_error (ann_dress c t) i = Some (y, Own) -> (exists f a m f', eat_from f a m t f') -> c = Chunks /\ ~ (length (zoct (hex_aux 16 (Z.of_nat (length t)) []) ++ [x0d; x0a]) <= i < length (zoct (hex_aux 16 (Z.of_nat (length t)) []) ++ [x0d; x0a]) + length t).
Proof.
  intros E (f & a & m & f' & Ef). pose proof (proj1 (Forall_forall _ _) (body_copy _ _ _ _ _ Ef)) as C. destruct c.
  - destruct (C _ (nth_error_In _ _ E)) as (q & X). discriminate X.
  - split; [reflexivity|]. intros [L1 L2]. destruct t as [|x t]; [destruct i; discriminate E|]. unfold ann_dress in E. rewrite nth_error_app2 in E by (rewrite own_len; exact L1). rewrite own_len, nth_error_app1 in E by lia.
    destruct (C _ (nth_error_In _ _ E)) as (q & X). discriminate X.
Qed.
End PROXY.
