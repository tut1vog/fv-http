(** One H1 sender slot. Its history contains only the head, generated
    segments and a terminal indication if any. The slot is never reused. *)
From Stdlib Require Import List Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec FwdSer HFContext HFUri
  HFOctets HFDecode HFGiven HFSend HFDuplexEx HFFlowEx HFExpectEx HFRelayFlowEx.
Import ListNotations String.StringSyntax.

Record slot := Slot { connection : nat; ordinal : nat; header : qhead; raw_head : bytes }.
Inductive event := Emit (wire data : bytes) | Finish (wire : bytes) (trailers : list field) | Cancel.
Definition raw e := match e with Emit w _ | Finish w _ => w | Cancel => [] end.
Definition data e := match e with Emit _ d => d | _ => [] end.
Definition written s t := raw_head s ++ flat_map raw t.
Definition body t := flat_map data t.
Definition kind_of s := req_kind (fst (fst (fst (header s)))) (snd (header s)).
Inductive live s : list event -> Prop :=
| Begin : ReqSent (header s) (raw_head s) [] -> live s []
| More t u d : live s t -> Puts (kind_of s) (snd (header s)) u d ->
  (kind_of s = KCount -> forall n, Announces (snd (header s)) n ->
    length (body t ++ d) <= n) -> live s (t ++ [Emit u d]).
Inductive run s : list event -> Prop :=
| Open t : live s t -> run s t
| Complete t w tr : live s t -> Ends (kind_of s) (snd (header s)) (body t) w tr ->
    run s (t ++ [Finish w tr])
| Stop t : live s t -> run s (t ++ [Cancel]).

Theorem stable s t u :
  written s (t ++ u) = written s t ++ flat_map raw u /\
  body (t ++ u) = body t ++ body u /\
  firstn (length t) (map (fun e => (connection s,ordinal s,e)) (t ++ u)) =
    map (fun e => (connection s,ordinal s,e)) t.
Proof.
  unfold written, body. rewrite !flat_map_app, app_assoc, firstn_map,
    firstn_app, firstn_all, Nat.sub_diag. now rewrite app_nil_r.
Qed.

Lemma live_sent s t : live s t -> ReqSent (header s) (written s t) (body t).
Proof.
  intros L. induction L as [H|t u d L IH P B].
  - unfold written. cbn. now rewrite app_nil_r.
  - destruct (stable s t [Emit u d]) as (W & D & _). rewrite W,D.
    change (ReqSent (header s) (written s t ++ (u ++ [])) (body t ++ (d ++ []))).
    rewrite !app_nil_r. unfold kind_of in *. destruct (header s) as [[[m v] k] fs].
    exact (req_sent_more _ _ _ _ _ _ _ _ IH P B).
Qed.
Theorem usable s t : live s t -> ReqPart (written s t) (header s) (body t).
Proof. intros H. exact (req_sent_gives _ _ _ (live_sent _ _ H)). Qed.

Definition materialize s t tr :=
  let '(m,v,k,fs) := header s in mkRequest m v (1,k) fs (body t) tr.
Theorem complete_wire s t w tr :
  live s t -> Ends (kind_of s) (snd (header s)) (body t) w tr ->
  exists c, ReqOctets strict (written s (t ++ [Finish w tr])) (materialize s t tr) c.
Proof.
  intros L E. pose proof (live_sent _ _ L) as H. rewrite (proj1 (stable _ _ _)).
  change (flat_map raw [Finish w tr]) with (w ++ []). rewrite app_nil_r.
  unfold materialize, kind_of in *. destruct (header s) as [[[m v] k] fs].
  exact (req_sent_ends _ _ _ _ _ _ _ _ H E).
Qed.

Theorem fixed_size s t w tr n :
  kind_of s = KCount -> Announces (snd (header s)) n ->
  Ends (kind_of s) (snd (header s)) (body t) w tr -> length (body t) = n.
Proof.
  intros K A E. rewrite K in E. inversion E; subst; [intuition discriminate|].
  eapply announces_one; eassumption.
Qed.

Definition counted := Slot 0 0 (qh q_e) hd_e.
Definition chunks := Slot 0 0 post_head (lines post).
Definition one := [Emit [x61] [x61]].
Definition next x := [Emit [x] [x]; Finish [] []].
Lemma two : Announces (snd (header counted)) 2.
Proof.
  split; [discriminate|]. split; [constructor; [apply matchb_spec; reflexivity|constructor]|repeat constructor].
Qed.
Lemma first_byte : live counted one.
Proof.
  apply (More _ []); [apply Begin|exact (PU_count _ [x61] 2 two ltac:(cbn;lia))|].
  - change (ReqSent (qh q_e) hd_e []). rewrite <- (app_nil_r hd_e).
    apply send_two; vm_compute; auto.
  - intros _ n N. rewrite (announces_one _ _ _ N two). cbn. lia.
Qed.
Theorem fixed_fork :
  run counted (one ++ [Cancel]) /\
  (forall x, run counted (one ++ next x)) /\
  body (one ++ next x61) <> body (one ++ next x62).
Proof.
  split; [now apply Stop,first_byte|]. split; [|discriminate]. intros x.
  apply (Complete _ (one ++ [Emit [x] [x]])).
  - apply More; [exact first_byte|exact (PU_count _ [x] 2 two ltac:(cbn;lia))|].
    intros _ n N. rewrite (announces_one _ _ _ N two). cbn. lia.
  - change (Ends KCount (snd (header counted)) [x61;x] [] []). constructor. exact two.
Qed.

Definition piece := Emit (lines [B "5"; B "hello"]) (B "hello").
Definition seal := Finish (chunk_enc hex [] []) [].
Lemma add_piece t : live chunks t -> live chunks (t ++ [piece]).
Proof.
  intros H. apply More; [exact H|exact (PU_chunks _ _ _ (proj1 two_ways))|discriminate].
Qed.
Lemma seal_chunks t : live chunks t -> run chunks (t ++ [seal]).
Proof.
  intros H. apply Complete; [exact H|].
  change (Ends KChunks (snd post_head) (body t) (chunk_enc hex [] []) []).
  constructor. intros y. exact (no_chunks_close [] y eq_refl).
Qed.
Theorem chunk_fork :
  live chunks [piece] /\ run chunks [piece;Cancel] /\
  run chunks [piece;seal] /\ run chunks [piece;piece;seal] /\
  length (body [piece;seal]) <> length (body [piece;piece;seal]).
Proof.
  assert (H : live chunks [piece]).
  { apply (add_piece []), Begin. exact (proj2 (stream_request [] [] CK_none)). }
  split; [exact H|]. split; [exact (Stop _ _ H)|]. split; [exact (seal_chunks _ H)|].
  split; [exact (seal_chunks _ (add_piece _ H))|discriminate].
Qed.

(** Terminal events cannot be followed by a further emission on this slot. *)
Lemma emissions s t : live s t -> Forall (fun e => exists w d, e = Emit w d) t.
Proof.
  induction 1; [constructor|]. apply Forall_app. split; [assumption|].
  constructor; [eauto|constructor].
Qed.
Theorem terminal s t e u :
  run s (t ++ e :: u) -> (forall w d, e <> Emit w d) -> u = [].
Proof.
  intros H N. destruct u as [|last u] using rev_ind; [reflexivity|].
  change (run s (t ++ (e :: u) ++ [last])) in H. rewrite app_assoc in H.
  assert (A : live s (t ++ e :: u)).
  { inversion H as [l L E|l w tr L _ E|l L E]; subst.
    - inversion L as [E|l w d B _ _ E]; [destruct (t ++ e :: u); discriminate|].
      apply app_inj_tail in E as [-> _]. exact B.
    - apply app_inj_tail in E as [-> _]. exact L.
    - apply app_inj_tail in E as [-> _]. exact L. }
  destruct (proj1 (Forall_forall _ _) (emissions _ _ A) e
    (in_or_app t (e :: u) e (or_intror (or_introl eq_refl)))) as (w & d & X).
  contradiction (N w d).
Qed.
