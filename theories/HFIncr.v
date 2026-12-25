(** * HF-III-B, reading as the octets come, and reading them at once (HF101, HF109, HF110)

    [HFServerRead] and [HFClientRead] judge an input that is there.  Here
    it comes in pieces, and the recipient may judge after any of them.

    - What it keeps: [feed] keeps the octets of the message it is reading,
      nothing of those before.  Of these it may drop what it has used:
      after the header section the method, the version and the fields
      decide the rest ([after_head]); inside the content, the place it has
      reached ([past_resume], [count_resume]).
    - What is settled: a message that was read stays read, with the same
      octets ([server_early], [client_early]); what is waited for is
      [MayWait] and [RNeedMore].
    - What was used up and what was given on: [Serving] has both;
      [serving_given], [serving_used].
    - How it ends: [Serving] ends when the message is over, at an error,
      when the connection ends or is lost, or when the recipient gives up,
      which is a connection lost from its own side.
    - When it is the same as reading at once: [feed_once] and
      [client_feed_once], the reference algorithms: always, in whatever
      pieces.  [serving_once], any server: always for what is read;
      for a refusal, unless it is a timeout, or came before the octets
      that show an error to be answered with 400. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole FwdSer HFContext
  HFOctets HFWaits HFDecode HFServerRead HFClientRead HFGiven.
Import ListNotations.

(** ** The reference algorithms, fed piece by piece *)

(** The octets that come after the message are left over. *)
Definition later (v : sverdict) (y : bytes) : sverdict := match v with SRead q r c => SRead q (r ++ y) c | _ => v end.
Inductive sstate := Kept (x : bytes) | Said (v : sverdict).
Definition feed (p : Profile) (s : sstate) (y : bytes) : sstate :=
  match s with
  | Said v => Said (later v y)
  | Kept x => match server_says p EOpen (x ++ y) with SWait => Kept (x ++ y) | v => Said v end
  end.
Definition closed (p : Profile) (e : ending) (s : sstate) : sverdict := match s with Said v => v | Kept x => server_says p e x end.

Lemma server_early p e x y : server_says p EOpen x <> SWait -> server_says p e (x ++ y) = later (server_says p EOpen x) y.
Proof.
  unfold server_says. intros N. destruct (spec p x) as [q r c|st|] eqn:E; [rewrite (spec_prefix_accept _ _ y _ _ _ E)|rewrite (spec_prefix_reject _ _ y _ E)|destruct (N eq_refl)]; reflexivity.
Qed.

(** However the input is cut into pieces and however it ends, the server
    that judges after each piece says what the one says that has it all. *)
Theorem feed_once p e ys : closed p e (fold_left (feed p) ys (Kept [])) = server_says p e (concat ys).
Proof.
  assert (G : forall ys s x, (s = Kept x \/ (server_says p EOpen x <> SWait /\ s = Said (server_says p EOpen x))) -> closed p e (fold_left (feed p) ys s) = server_says p e (x ++ concat ys)).
  { clear ys. induction ys as [|y ys IH]; intros s x H; cbn [fold_left concat].
    - rewrite app_nil_r. destruct H as [->|[N ->]]; [reflexivity|]. cbn [closed]. pose proof (server_early p e x [] N) as K. rewrite app_nil_r in K. rewrite K.
      destruct (server_says p EOpen x); cbn [later]; rewrite ?app_nil_r; reflexivity.
    - rewrite app_assoc. apply IH. destruct H as [->|[N ->]]; cbn [feed].
      + destruct (server_says p EOpen (x ++ y)) eqn:E; [right|right|left; reflexivity|right]; (split; [discriminate|reflexivity]).
      + right. rewrite (server_early p EOpen x y N). split; [|reflexivity]. destruct (server_says p EOpen x); cbn [later]; congruence. }
  exact (G ys (Kept []) [] (or_introl eq_refl)).
Qed.
(** So the pieces do not matter. *)
Corollary feed_pieces p e ys zs : concat ys = concat zs -> closed p e (fold_left (feed p) ys (Kept [])) = closed p e (fold_left (feed p) zs (Kept [])).
Proof. intros E. rewrite !feed_once, E. reflexivity. Qed.
(** What it keeps while it waits is what has come. *)
Theorem feed_kept p ys x : fold_left (feed p) ys (Kept []) = Kept x -> x = concat ys.
Proof.
  assert (G : forall ys s, match fold_left (feed p) ys s with Kept x => exists x0, s = Kept x0 /\ x = x0 ++ concat ys | Said _ => True end).
  { clear. induction ys as [|y ys IH]; intros s; cbn [fold_left concat]; [destruct s as [x0|]; [exists x0; rewrite app_nil_r; auto|exact I]|].
    specialize (IH (feed p s y)). destruct (fold_left (feed p) ys (feed p s y)) as [z|]; [|exact I]. destruct IH as (x0 & E & ->). destruct s as [x1|v]; [|discriminate E]. cbn [feed] in E.
    destruct (server_says p EOpen (x1 ++ y)); try discriminate E. injection E as <-. exists x1. rewrite app_assoc. auto. }
  intros E. specialize (G ys (Kept [])). rewrite E in G. destruct G as (x0 & X & ->). injection X as <-. reflexivity.
Qed.

(** *** The client *)
Definition clater (v : cverdict) (y : bytes) : cverdict := match v with CRead r x' c => CRead r (x' ++ y) c | _ => v end.
Inductive cstate := CKept (x : bytes) | CSaid (v : cverdict).
Definition cfeed (ro : rrole) (m : bytes) (s : cstate) (y : bytes) : cstate :=
  match s with
  | CSaid v => CSaid (clater v y)
  | CKept x => match client_says ro EOpen m (x ++ y) with CWait => CKept (x ++ y) | v => CSaid v end
  end.
Definition cclosed (ro : rrole) (m : bytes) (e : ending) (s : cstate) : cverdict := match s with CSaid v => v | CKept x => client_says ro e m x end.

(** A header section that announces the chunked coding can always be
    followed by good content: where nothing helps any more, it was not on
    its way. *)
Lemma chunked_head_more ro m x y : ChunkedHead ro m x -> ChunkedHead ro m (x ++ y).
Proof.
  intros (minor & st & rs & fs & x1 & v & H & R). destruct (rhead_cut _ _ _ _ _ _ _ H) as (u & -> & _ & G). exists minor, st, rs, fs, (x1 ++ y), v. rewrite <- app_assoc. split; [apply G|exact R].
Qed.
Lemma chunked_head_later ro m x y : RAllowed ro false m x RReject -> ChunkedHead ro m (x ++ y) -> ChunkedHead ro m x.
Proof.
  intros A (minor & st & rs & fs & x1 & v & H & T & N & M & CL & E & V). destruct (rhead_cut _ _ _ _ _ _ _ H) as (u & Eu & _ & G).
  destruct (Nat.le_gt_cases (length u) (length x)) as [L|L].
  - destruct (app_le_prefix u x x1 y (eq_sym Eu) L) as (t & ->). exists minor, st, rs, fs, t, v. split; [apply G|auto 8].
  - exfalso. destruct (app_le_prefix x u y x1 Eu ltac:(lia)) as (t & ->). apply A. set (z := chunk_enc hex [] [] ++ []).
    pose proof (no_chunks_close [] [] eq_refl : Chunked strict z [] [] []) as C. destruct (chunked_name _ V) as (V1 & V2 & V3).
    pose proof (Chunked_mono strict (rp_base (rfloor ro)) (profile_le_strict _) _ _ _ _ C) as C'.
    exists (t ++ z), false. do 3 eexists. split; [|discriminate]. rewrite app_assoc.
    refine (Rs_intro (rfloor ro) false m _ 1 minor st rs fs z [] [] [] (if negb (is_nil_list (field_values s_content_length fs)) || (minor =? 0) then CClose else CKeep) CClose (G z) eq_refl _ _).
    + assert (TE : field_values s_transfer_encoding fs <> []) by (intros X; rewrite X in E; discriminate E).
      apply RB_framed; [exact T|exact N|left; exact TE|]. apply B_chunked; try exact C'; rewrite ?E; try assumption.
      * discriminate.
      * constructor; [exact V1|constructor].
      * intros X. congruence.
      * intros X. congruence.
      * cbn [map]. rewrite V2. intros X. destruct (X eq_refl).
      * cbn [last]. rewrite V3. discriminate.
      * cbn [existsb]. unfold comp_param. rewrite V3. discriminate.
    + destruct (_ || _); [reflexivity|left; reflexivity].
Qed.

(** A response that was read stays, for the algorithm to the letter. *)
Lemma resp_exec_ok rp e n n' m x y a x' : n <= n' -> resp_exec rp false n m x = Ok a x' -> resp_exec rp e n' m (x ++ y) = Ok a (x' ++ y).
Proof.
  intros L. unfold resp_exec. destruct (rhead_exec rp n x) as [[[[[maj minor] st] rs] fs] x1|s0| |] eqn:H; try discriminate.
  rewrite (rhead_exec_prefix rp _ _ _ y L) by (rewrite H; exact I). rewrite H. cbn [extend]. destruct (negb (maj =? 1)); [discriminate|]. unfold rbody_exec.
  destruct (tunnel m st); [cbn; intros X; injection X as <- <-; reflexivity|]. destruct (no_body m st); [cbn; intros X; injection X as <- <-; reflexivity|].
  destruct (_ || _); [discriminate|]. intros X. destruct (body_exec (rp_base rp) n minor fs x1) as [[[b tr] f] z| | |] eqn:B; try discriminate X.
  rewrite (body_exec_prefix (rp_base rp) n n' minor fs x1 y L) by (rewrite B; exact I). rewrite B. cbn in X |- *. injection X as <- <-. reflexivity.
Qed.

Lemma client_early ro e m x y : client_says ro EOpen m x <> CWait -> client_says ro e m (x ++ y) = clater (client_says ro EOpen m x) y.
Proof.
  unfold client_says. cbn [finished]. destruct (spec_resp rlenient false m x) as [r x' c| |] eqn:E; intros N; [..|destruct (N eq_refl)].
  - unfold spec_resp in *. destruct (resp_exec rlenient false (S (length x)) m x) as [[r0 c0] x0|?| |] eqn:F; try discriminate E. injection E as -> -> ->.
    rewrite (resp_exec_ok rlenient (finished e) (S (length x)) (S (length (x ++ y))) m x y _ _ ltac:(rewrite length_app; lia) F). reflexivity.
  - pose proof (rlenient_sound ro false m x) as A. rewrite E in A.
    assert (R : forall eof, spec_resp rlenient eof m (x ++ y) = RReject).
    { intros eof. unfold spec_resp in *. destruct (resp_exec rlenient false (S (length x)) m x) as [[r0 c0] x0|?| |] eqn:F; try discriminate E.
      rewrite (resp_exec_err rlenient false eof (S (length x)) (S (length (x ++ y))) m x y _ ltac:(rewrite length_app; lia) F). reflexivity. }
    rewrite !R. assert (Nx : x ++ y <> []).
    { intros X. apply app_eq_nil in X as [-> ->]. vm_compute in E. discriminate E. }
    destruct (x ++ y) as [|b z] eqn:Z; [destruct (Nx eq_refl)|]. rewrite <- Z.
    assert (D : (if chunked_head_dec ro m (x ++ y) then CIncomplete else CRefuse) = clater (if chunked_head_dec ro m x then CIncomplete else CRefuse) y).
    { destruct (chunked_head_dec ro m x) as [C|C], (chunked_head_dec ro m (x ++ y)) as [C'|C']; try reflexivity; exfalso; [exact (C' (chunked_head_more _ _ _ _ C))|exact (C (chunked_head_later _ _ _ _ A C'))]. }
    destruct e; exact D.
Qed.
Theorem client_feed_once ro m e ys : cclosed ro m e (fold_left (cfeed ro m) ys (CKept [])) = client_says ro e m (concat ys).
Proof.
  assert (G : forall ys s x, (s = CKept x \/ (client_says ro EOpen m x <> CWait /\ s = CSaid (client_says ro EOpen m x))) -> cclosed ro m e (fold_left (cfeed ro m) ys s) = client_says ro e m (x ++ concat ys)).
  { clear ys. induction ys as [|y ys IH]; intros s x H; cbn [fold_left concat].
    - rewrite app_nil_r. destruct H as [->|[N ->]]; [reflexivity|]. cbn [cclosed]. pose proof (client_early ro e m x [] N) as K. rewrite app_nil_r in K. rewrite K.
      destruct (client_says ro EOpen m x); cbn [clater]; rewrite ?app_nil_r; reflexivity.
    - rewrite app_assoc. apply IH. destruct H as [->|[N ->]]; cbn [cfeed].
      + destruct (client_says ro EOpen m (x ++ y)) eqn:E; try (left; reflexivity); right; (split; [discriminate|reflexivity]).
      + right. rewrite (client_early ro EOpen m x y N). split; [|reflexivity]. destruct (client_says ro EOpen m x); cbn [clater]; congruence. }
  exact (G ys (CKept []) [] (or_introl eq_refl)).
Qed.

(** ** Any server that reads as the octets come

    [Serving lim lv x e v g]: [x] has come and the connection stands at
    [e]; the server has given the pieces [g] of the content to its
    application, and has judged ([v]) or not yet.  It may judge at any
    time, not only when it has to; giving up is [ELost]. *)
Inductive Serving (lim : limits) (lv : level) : bytes -> ending -> option sverdict -> list bytes -> Prop :=
| SV_start : Serving lim lv [] EOpen None []
| SV_arrive x g y : Serving lim lv x EOpen None g -> Serving lim lv (x ++ y) EOpen None g
| SV_give x e g h d : Serving lim lv x e None g -> d <> [] -> ReqPart x h (concat g ++ d) -> Serving lim lv x e None (g ++ [d])
| SV_end x g e : Serving lim lv x EOpen None g -> e <> EOpen -> Serving lim lv x e None g
| SV_judge x e g v : Serving lim lv x e None g -> ServerSays lim lv e x v -> v <> SWait -> Serving lim lv x e (Some v) g
| SV_later x g v y : Serving lim lv x EOpen (Some v) g -> Serving lim lv (x ++ y) EOpen (Some (later v y)) g
| SV_over x g v e : Serving lim lv x EOpen (Some v) g -> Serving lim lv x e (Some v) g.

(** *** A refusal and the octets that come after it *)
Lemma allowed_more x y st : Allowed x (OReject st) -> st <> 408 -> (Must400 (x ++ y) -> st = 400 \/ limit st) -> Allowed (x ++ y) (OReject st).
Proof.
  assert (HM : forall p rl fs x1, Head p x rl fs x1 -> Head p (x ++ y) rl fs (x1 ++ y)).
  { intros p rl fs x1 H. destruct (head_cut _ _ _ _ _ H) as (u & -> & _ & G). rewrite <- app_assoc. apply G. }
  assert (PM : forall p pos c x1, pline p pos x = LOk c x1 -> pline p pos (x ++ y) = LOk c (x1 ++ y)).
  { intros p pos c x1 H. destruct (pline_cut _ _ _ _ _ H) as (u & -> & _ & G). rewrite <- app_assoc. apply G. }
  intros A N M. cbn [Allowed] in *. destruct A as [(B & C & D)|[[E H]|[[E H]|[[E H]|[[E H]|[[E H]|[[E _]|L]]]]]]].
  - left. split; [|split].
    + destruct B as [B|[[B H]|[B H]]]; [auto|right; left|right; right]; (split; [exact B|]).
      * destruct H as (m & t & maj & minor & x1 & R & V). exists m, t, maj, minor, (x1 ++ y). split; [|exact V].
        clear - R PM. revert R. generalize dependent x. intros x PM R. induction R as [x x1 rl x' K E _ IH|x c x1 rl E L];
          destruct (pline_cut _ _ _ _ _ E) as (u & -> & _ & H); rewrite <- app_assoc;
          [apply (RS_skip _ _ (x1 ++ y)); [exact K|apply H|apply IH; intros p pos c x2 H2; destruct (pline_cut _ _ _ _ _ H2) as (w & -> & _ & G); rewrite <- app_assoc; apply G]|apply (RS_line _ _ c); [apply H|exact L]].
      * destruct H as (rl & fs & x1 & H & K). exists rl, fs, (x1 ++ y). split; [exact (HM _ _ _ _ H)|exact K].
    + intros (z & r & c & cl & R). apply C. exists (y ++ z), r, c, cl. rewrite app_assoc. exact R.
    + intros X. destruct (M X) as [E|L]; [exact E|]. destruct B as [B|[[B _]|[B _]]]; [exact B|subst; destruct L as [L|[L|L]]; discriminate L..].
  - right. left. split; [exact E|]. destruct H as (rl & fs & x1 & H & K). exists rl, fs, (x1 ++ y). split; [exact (HM _ _ _ _ H)|exact K].
  - do 2 right. left. split; [exact E|]. intros (z & c & x1 & rl & P & L). apply H. exists (y ++ z), c, x1, rl. rewrite app_assoc. auto.
  - do 3 right. left. split; [exact E|]. destruct H as (r & x' & c & R & K). exists r, (x' ++ y), c. split; [exact (req_more _ _ _ _ _ _ R)|exact K].
  - do 4 right. left. split; [exact E|]. destruct H as (c & x1 & m & t & v & P & L & K). exists c, (x1 ++ y), m, t, v. split; [exact (PM _ _ _ _ P)|auto].
  - do 5 right. left. split; [exact E|]. destruct H as (rl & fs & x1 & H & K). exists rl, fs, (x1 ++ y). split; [exact (HM _ _ _ _ H)|exact K].
  - contradiction.
  - do 7 right. exact L.
Qed.
Theorem refusal_more lim lv x y st : Refusal lim lv x st -> st <> 408 -> (Only400 (x ++ y) -> st = 400 \/ limit st) -> Refusal lim Must (x ++ y) st.
Proof.
  intros (A & L & _) N M. split; [apply (allowed_more _ _ _ A N); intros X; exact (M (or_introl X))|]. split.
  - intros K. destruct (L K) as (u & z & -> & X & Y). exists u, (z ++ y). split; [symmetry; apply app_assoc|auto].
  - split; [exact M|]. split; [contradiction|]. intros [].
Qed.

(** The condition is met once the header section is over: an error that
    asks for 400 is then there or not. *)
Theorem header_settles x y m t minor fs x1 : Head lenient_req x (m, t, (1, minor)) fs x1 -> Only400 (x ++ y) -> Only400 x.
Proof.
  intros H [(m' & t' & minor' & fs' & x1' & H' & K)|[_ N]].
  - left. pose proof (head_strict_lenient _ _ _ _ H') as HL. destruct (head_cut _ _ _ _ _ H) as (u & -> & Nu & G). rewrite <- app_assoc in HL, H'.
    destruct (head_one _ _ _ _ _ _ _ _ (G (x1 ++ y)) HL) as (_ & _ & <-). destruct (head_cut _ _ _ _ _ H') as (u' & E & _ & G'). apply app_inv_tail in E as <-. exists m', t', minor', fs', x1. split; [apply G'|exact K].
  - exfalso. apply N. destruct (head_cut _ _ _ _ _ H) as (u & -> & _ & G). exists (m, t, (1, minor)), fs, (x1 ++ y). rewrite <- app_assoc. apply G.
Qed.

Lemma says_must lim lv e x v : ServerSays lim lv e x v -> ServerSays lim Must e x v.
Proof.
  intros H. destruct H as [q r c R|st (A & L & B & C & _)| |a N Nq [Bn _] Da Do|]; [apply SS_read; exact R| |constructor; assumption|apply SS_incomplete; [exact N|exact Nq|split; [exact Bn|intros []]|exact Da|exact Do]|constructor; assumption].
  apply SS_refuse. split; [exact A|]. split; [exact L|]. split; [exact B|]. split; [exact C|]. intros [].
Qed.

(** What it has said, it said on what had come by then. *)
Lemma serving_said lim lv x e v g : Serving lim lv x e v g -> match v with
  | None => True
  | Some (SRead q r c) => Req lenient_req x q r c
  | Some v => (e <> EOpen /\ ServerSays lim lv e x v) \/ exists st x1 y, v = SRefuse (Some st) /\ x = x1 ++ y /\ Refusal lim lv x1 st
  end.
Proof.
  induction 1 as [|x g y _ _|x e g h d _ _ _ _|x g e _ _ _|x e g v _ _ H N|x g v y _ IH|x g v e _ IH]; try exact I.
  - inversion H as [q r c R|st F|_ _|a E _ _ _|E _]; subst; [exact R|right; exists st, x, []; rewrite app_nil_r; auto|contradiction|left; auto|left; auto].
  - destruct v as [q r c|a| |]; cbn [later]; [exact (req_more _ _ _ _ _ _ IH)|..]; (destruct IH as [[E _]|(st & x1 & z & E & -> & F)]; [destruct (E eq_refl)|right; exists st, x1, (z ++ y); rewrite app_assoc; auto]).
  - destruct v as [q r c|a| |]; [exact IH|..]; (destruct IH as [[E _]|K]; [destruct (E eq_refl)|right; exact K]).
Qed.

(** The five questions end here.  What the server says while the octets
    come, it may say of all of them at once.  For a request that it reads
    there is no condition.  For a refusal there are two, on the whole
    input: it is no timeout that came too early, and no error asks for 400
    that it had not seen. *)
Theorem serving_once lim lv x e v g : Serving lim lv x e (Some v) g ->
  (forall st, v = SRefuse (Some st) -> (st = 408 -> e <> EOpen /\ NoRequest x /\ ReqBegun Must x) /\ (Only400 x -> st = 400 \/ limit st)) ->
  ServerSays lim Must e x v.
Proof.
  intros H C. apply serving_said in H. destruct v as [q r c|a| |]; [apply SS_read; exact H|..];
    (destruct H as [[_ H]|(st & x1 & y & E & -> & F)]; [exact (says_must _ _ _ _ _ H)|]); try discriminate E.
  injection E as ->. destruct (C st eq_refl) as [C1 C2]. destruct (Nat.eq_dec st 408) as [->|N].
  - destruct (C1 eq_refl) as (E1 & E2 & E3). apply SS_incomplete; [exact E1|exact E2|exact E3|auto|]. intros X. destruct (C2 X) as [K|[K|[K|K]]]; discriminate K.
  - apply SS_refuse. exact (refusal_more _ _ _ _ _ F N C2).
Qed.
Corollary serving_reads lim lv x e q r c g : Serving lim lv x e (Some (SRead q r c)) g -> ServerSays lim lv e x (SRead q r c).
Proof. intros H. apply SS_read. exact (serving_said _ _ _ _ _ _ H). Qed.

(** And the other way: what may be said of all at once, a server that
    was fed in pieces may say. *)
Theorem once_serving lim lv ys e v : ServerSays lim lv e (concat ys) v -> v <> SWait -> Serving lim lv (concat ys) e (Some v) [].
Proof.
  intros H N. apply SV_judge; [|exact H|exact N]. assert (K : Serving lim lv (concat ys) EOpen None []) by exact (SV_arrive _ _ [] [] (concat ys) (SV_start _ _)).
  destruct e; [exact K|apply SV_end; [exact K|discriminate]..].
Qed.

(** Two servers with the same input, in whatever pieces: if both read a
    request it is the same, and the same is left. *)
Theorem serving_agree lim1 lim2 lv1 lv2 x e1 e2 q1 r1 c1 g1 q2 r2 c2 g2 :
  Serving lim1 lv1 x e1 (Some (SRead q1 r1 c1)) g1 -> Serving lim2 lv2 x e2 (Some (SRead q2 r2 c2)) g2 -> r1 = r2 /\ req_sim q1 q2.
Proof. intros H1 H2. exact (req_one_cut _ _ _ _ _ _ _ _ _ (serving_said _ _ _ _ _ _ H1) (serving_said _ _ _ _ _ _ H2)). Qed.

(** *** Used up, and given on *)
Lemma serving_part lim lv x e v g : Serving lim lv x e v g -> g = [] \/ exists h, ReqPart x h (concat g).
Proof.
  induction 1 as [|x g y _ IH|x e g h d _ _ _ P|x g e _ IH _|x e g v _ IH _ _|x g v y _ IH|x g v e _ IH]; auto.
  - destruct IH as [->|(h & P)]; [auto|right; exists h; exact (req_part_more _ _ _ _ P)].
  - right. exists h. rewrite concat_app. cbn [concat]. rewrite app_nil_r. exact P.
  - destruct IH as [->|(h & P)]; [auto|right; exists h; exact (req_part_more _ _ _ _ P)].
Qed.
(** What was given on is the beginning of the content of the request that
    is read; the rest of it is there when the request is. *)
Theorem serving_given lim lv x e q r c g : Serving lim lv x e (Some (SRead q r c)) g -> Starts (concat g) (req_body q).
Proof.
  intros H. pose proof (serving_said _ _ _ _ _ _ H) as R. cbn in R. destruct (serving_part _ _ _ _ _ _ H) as [->|([[[m t] minor] fs] & P)]; [exists (req_body q); reflexivity|].
  rewrite <- (app_nil_r x) in R. exact (proj2 (proj2 (proj2 (proj2 (req_part_final _ _ _ _ _ _ _ _ _ _ P R))))).
Qed.
(** The octets used up are those of the request; content that was given on
    before that does not move the place where the next message begins. *)
Theorem serving_used lim lv x e q r c g : Serving lim lv x e (Some (SRead q r c)) g -> exists u, x = u ++ r /\ ReqOctets lenient_req u q c.
Proof. intros H. exact (server_reads _ _ _ _ _ _ _ (serving_reads _ _ _ _ _ _ _ _ H)). Qed.
(** The end of the connection leaves no server waiting. *)
Theorem serving_ends lim lv x e g : Serving lim lv x e None g -> e <> EOpen -> exists v, v <> SWait /\ Serving lim lv x e (Some v) g.
Proof.
  intros H N. destruct (server_exists lim lv e x) as (v & _ & S0 & _). pose proof (ended_settled _ _ _ _ _ N S0) as W. exists v. split; [exact W|exact (SV_judge _ _ _ _ _ _ H S0 W)].
Qed.

(** ** Any client *)
Theorem client_before ro e m x y v : ClientSays ro EOpen m x v -> v <> CWait -> (v = CIncomplete -> ChunkedHead ro m x) -> ClientSays ro e m (x ++ y) (clater v y).
Proof.
  intros H N I0. assert (RM : RAllowed ro false m x RReject -> RAllowed ro false m (x ++ y) RReject).
  { intros A (z & e0 & r & x' & c & R & _). apply A. exists (y ++ z), e0, r, x', c. rewrite app_assoc. split; [exact R|discriminate]. }
  inversion H as [r x' c R|A C|A C _|E|_ _ _|E]; subst; cbn [clater]; try congruence.
  - apply CS_read. exact (rsp_more _ _ _ _ _ _ _ _ R).
  - apply CS_refuse; [exact (RM A)|]. intros X. exact (C (chunked_head_later _ _ _ _ A X)).
  - pose proof (chunked_head_more ro m x y (I0 eq_refl)) as X. exact (CS_broken _ _ _ _ (RM A) (or_introl X) (chunked_not_broken _ _ _ X)).
Qed.

(** ** What has to be kept *)

(** The header section has come to its end: of the octets so far only the
    request-line and the fields matter for what follows. *)
Theorem after_head p u m t minor fs y q r c : Head p u (m, t, (1, minor)) fs [] -> Req p (u ++ y) q r c ->
  req_method q = m /\ req_target q = t /\ req_version q = (1, minor) /\ fs_sim fs (req_fields q) /\
  exists f, ReqBody p m minor (req_fields q) y (req_body q) (req_trailers q) r f /\ (c = false -> f = false /\ persistent minor (req_fields q) = true).
Proof.
  intros H R. destruct (head_cut _ _ _ _ _ H) as (u' & E & _ & G). rewrite app_nil_r in E. subst u'.
  inversion R as [? m' t' maj minor' fs' x1 b tr ? f ? H' M _ _ _ B K]; subst. destruct (head_one _ _ _ _ _ _ _ _ (G y) H') as (E & V & <-). injection E as -> -> ->.
  cbn. do 4 (split; [auto|]). exists f. auto.
Qed.

(** [Past x d y]: whole chunks have been used from [x], their data is [d],
    and [y] is what comes after them. *)
Inductive Past (p : Profile) : bytes -> bytes -> bytes -> Prop :=
| PA_none x : Past p x [] x
| PA_chunk x x1 hs ext d x2 e y : line false (bare_cr_chunk p) x = LOk (hs ++ ext) x1 -> matches chunk_size hs -> matches chunk_ext ext -> 0 < hex_value hs ->
    length d = hex_value hs -> x1 = d ++ CR :: LF :: x2 -> Past p x2 e y -> Past p x (d ++ e) y.
(** They can be dropped with their octets: the rest is read as a chunked
    content of its own. *)
Theorem past_resume p x d y : Past p x d y -> forall z b tr x', Chunked p (x ++ z) b tr x' <-> exists b', b = d ++ b' /\ Chunked p (y ++ z) b' tr x'.
Proof.
  induction 1 as [x|x x1 hs ext d x2 e y E H X P L Ex _ IH]; intros z b tr x'.
  - split; [intros C; exists b; auto|intros (b' & -> & C); exact C].
  - assert (E' : line false (bare_cr_chunk p) (x ++ z) = LOk (hs ++ ext) (x1 ++ z)) by exact (line_app_ok _ _ _ _ _ _ E). split.
    + intros C. inversion C as [? x1' zs ext' ? ? F Z X' _|? x1' hs' ext' d' x2' b0 ? ? F H' X' P' L' Ex' C2]; subst; rewrite E' in F; injection F as F1 F2.
      * destruct (size_one _ _ _ _ (or_introl H) X (or_intror Z) X' F1) as [<- _]. pose proof (zeros_value _ Z). lia.
      * destruct (size_one _ _ _ _ (or_introl H) X (or_introl H') X' F1) as [<- _]. rewrite <- app_assoc in F2. cbn [List.app] in F2.
        destruct (app_same_len d d' _ _ F2 ltac:(lia)) as [<- F3]. injection F3 as <-. apply IH in C2 as (b' & -> & C3). exists b'. split; [apply app_assoc|exact C3].
    + intros (b' & -> & C). rewrite <- app_assoc. apply (C_chunk p _ (x1 ++ z) hs ext d (x2 ++ z)); auto; [rewrite Ex, <- app_assoc; reflexivity|]. apply IH. eauto.
Qed.
(** Under Content-Length the number of octets still to come is enough. *)
Theorem count_resume (n : nat) (u z b r : bytes) : length u <= n -> (u ++ z = b ++ r /\ length b = n <-> exists b', b = u ++ b' /\ z = b' ++ r /\ length b' = n - length u).
Proof.
  intros L. split.
  - intros [E Lb]. destruct (app_le_prefix u b z r E ltac:(lia)) as (b' & ->). exists b'. rewrite <- app_assoc in E. apply app_inv_head in E. rewrite length_app in Lb. split; [reflexivity|]. split; [exact E|lia].
  - intros (b' & -> & -> & Lb). split; [apply app_assoc|rewrite length_app; lia].
Qed.

(** ** Why the connection ended (HF-F65)

    [ending] is what a reader can see: still open, closed by the peer in
    the way the transport provides ([EFin]), or otherwise over ([ELost]).
    [ELost] stands for three causes that a reader cannot tell apart by the
    octets: a fault of the connection, the reader giving up of its own
    accord, and the reader having waited as long as it is prepared to
    (RFC 9110 §15.5.9).  [halt] names the cause.  That the time has run
    out is an external event: it is a premise, and no clock is modelled.

    What the cause decides beyond the verdict: who stops ([by_self]), and
    whether the reader itself has given up the octets that might still
    come ([gives_up]).  [HFServerConn] and [HFClientConn] take the ending
    as a step of the peer ([W_end], [K_end]) or close of their own accord
    ([W_shut], [K_close]) in HF-III-C. *)
Inductive halt := HOpen | HPeer | HFault | HAbandon | HTimeout.
Definition ending_of (h : halt) : ending := match h with HOpen => EOpen | HPeer => EFin | _ => ELost end.
Definition by_self (h : halt) : bool := match h with HAbandon | HTimeout => true | _ => false end.
Definition gives_up (h : halt) : bool := match h with HOpen | HPeer | HFault => false | _ => true end.

(** The server's verdict for a cause.  A timeout may be told while the
    transport is still open (a 408 before closing); and 408 is only for a
    timeout. *)
Definition Judged (lim : limits) (lv : level) (h : halt) (x : bytes) (v : sverdict) : Prop :=
  (ServerSays lim lv (ending_of h) x v \/ (h = HTimeout /\ ServerSays lim lv EOpen x v)) /\ (v = SRefuse (Some 408) -> h = HTimeout).

Theorem judged_408 lim lv h x : Judged lim lv h x (SRefuse (Some 408)) -> h = HTimeout.
Proof. intros [_ T]. exact (T eq_refl). Qed.
Theorem judged_says lim lv h x v : Judged lim lv h x v -> exists e, ServerSays lim lv e x v.
Proof. intros [[S|[_ S]] _]; eexists; exact S. Qed.
Theorem says_judged lim lv h x v : ServerSays lim lv (ending_of h) x v -> v <> SRefuse (Some 408) -> Judged lim lv h x v.
Proof. intros S N. split; [left; exact S|intros E; contradiction]. Qed.
Theorem timeout_judged lim lv e x v : e <> EFin -> ServerSays lim lv e x v -> Judged lim lv HTimeout x v.
Proof. intros N S. split; [|intros _; reflexivity]. destruct e; [right; auto|contradiction|left; exact S]. Qed.

(** A fault and giving up read the same; they differ in who stopped. *)
Theorem fault_abandon_read lim lv x v : Judged lim lv HFault x v <-> Judged lim lv HAbandon x v.
Proof. split; intros [[S|[E _]] T]; try discriminate E; (split; [left; exact S|intros X; discriminate (T X)]). Qed.
Theorem fault_abandon_differ : ending_of HFault = ending_of HAbandon /\ by_self HFault <> by_self HAbandon.
Proof. split; [reflexivity|discriminate]. Qed.

(** The server reads the same whether the peer closed or the connection
    failed: it asks only whether more can come.  The client does not: a
    response delimited by the close is complete only on [EFin]
    ([HFClientRead.byclose_lost]). *)
Lemma says_lost lim lv x v : ServerSays lim lv EFin x v <-> ServerSays lim lv ELost x v.
Proof.
  split; intros H; destruct H as [q r c R|st F|E _|a E N Bg A O|E B]; try discriminate E;
    [apply SS_read; exact R|apply SS_refuse; exact F|apply SS_incomplete; [discriminate|exact N|exact Bg|exact A|exact O]|apply SS_end; [discriminate|exact B]
    |apply SS_read; exact R|apply SS_refuse; exact F|apply SS_incomplete; [discriminate|exact N|exact Bg|exact A|exact O]|apply SS_end; [discriminate|exact B]].
Qed.
Theorem peer_fault_read lim lv x v : Judged lim lv HPeer x v <-> Judged lim lv HFault x v.
Proof.
  split; intros [[S|[E _]] T]; try discriminate E; (split; [left; apply says_lost; exact S|intros X; discriminate (T X)]).
Qed.
