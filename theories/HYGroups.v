(** Local instant and stable instance of each H2 response, including
    informational responses. A continuation completes one field block. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes HFUri Spec HFH2Fields HFH2Frames HFH2Message HFH2Examples
 HFH2Control HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Ex HFYLocal HFYHead HFYWire2.
Import ListNotations String.StringSyntax.

Definition group t i k := nth_error (parts (said_units Server i t)) k.
Definition starts t i k u := exists r, group t i k = Some (u :: r).
Theorem extends t tail i k u : starts t i k u -> starts (t ++ tail) i k u.
Proof.
  intros [r N]. unfold starts,group,said_units. rewrite said_app.
  destruct (uscan_more (said_ Server t) (said_ Server tail)) as [v V].
  rewrite V, stream_app. destruct (parts_more _ (stream_units i v) _ _ N) as (w & E & _).
  exists (r ++ w). exact E.
Qed.
Definition issued_at (p : nat -> policy2) env t n i k d :=
  exists u, starts (firstn (S n) t) i k u /\ group (firstn n t) i k = None /\
  u_item u = Msg (Fields (Headers false) (fields d)) /\ issued (p k) env i t n d.
Theorem retained p e t n i k d tail s :
  issued_at p e t n i k d -> WRun lim top (t ++ tail) s ->
  issued_at p e (t ++ tail) n i k d.
Proof.
  intros (u & A & B & C & I) R.
  destruct I as (X & (l & f & z & fin & E) & D).
  assert (N : n < length t) by (apply nth_error_Some; congruence).
  exists u. rewrite !firstn_app. replace (S n - length t) with 0 by lia.
  replace (n - length t) with 0 by lia. cbn [firstn]. rewrite !app_nil_r.
  split; [exact A|]. split; [exact B|]. split; [exact C|].
  eapply issued_stable; [split; [exact X|split; [now exists l,f,z,fin|exact D]]|exact R].
Qed.
Definition hint := [o 8;o 3] ++ B "103".
Definition success := ok_ ++ [o 15;o 13;o 1;o 50].
Definition tag := [o 15;o 19;o 3;x22;x61;x22].
Definition series :=
  pass_ Client magic_len (head_ 1 5 (get_ ++ auth (B "a"))) ++
  pass_ Server 0 (head_ 1 4 hint) ++ pass_ Server 0 (head_ 1 4 hint) ++
  pass_ Server 0 (head_ 1 4 success) ++ pass_ Server 0 (data_ 1 0 (B "h")) ++
  pass_ Server 0 (data_ 1 0 (B "i")) ++ pass_ Server 0 (head_ 1 5 tag).
Definition trace := told series.
Lemma valid_run : WRun lim top trace (ends_in series).
Proof. apply told_runs;vm_compute;reflexivity. Qed.
Definition msgs2 := [Head false hints;Head false hints;Head false ok;
  Chunk false (B "h");Chunk false (B "i");Head true etag].
Lemma shape : events_of (kept_units Client 1 trace) = msgs2.
Proof. vm_compute;reflexivity. Qed.

Definition interim := Choose (ForRequest 1) 103 hints [] Reject.
Definition final := Choose (ForRequest 1) 200 ok [B "hi"] (ApplyTo 1).
Definition plan (k : nat) : policy2 := fun e i es =>
  match es with Head _ _ :: _ => if k <? 2 then interim else final
  | _ => admit2 (Connection Shutdown) e i es end.
Definition hints_at n := mkUnit n n 1 (Msg (Fields (Headers false) hints)).
Definition last_units := skipn 2 (said_units Server 1 trace).
Theorem decisions :
  issued_at plan env1 trace 4 1 0 interim /\
  issued_at plan env1 trace 8 1 1 interim /\
  issued_at plan env1 trace 12 1 2 final.
Proof.
  split; [|split].
  all: eexists; split; [eexists;vm_compute;reflexivity|]; split; [vm_compute;reflexivity|];
    split; [reflexivity|]; split; [eexists;exact valid_run|];
    split; [do 4 eexists; vm_compute;reflexivity|vm_compute;reflexivity].
Qed.
Theorem delivered :
  Delivered trace Client 1 0 [hints_at 0] /\ Delivered trace Client 1 1 [hints_at 1] /\
  Delivered trace Client 1 2 last_units /\ hints_at 0 <> hints_at 1 /\
  map u_from last_units = [2;3;4;5] /\
  body (events_of last_units) = concat (pieces final).
Proof.
  split; [|split; [|split]].
  1,2: split; [vm_compute;reflexivity|exists [];eexists;split;[vm_compute;reflexivity|right;split;vm_compute;reflexivity]].
  - split; [vm_compute;reflexivity|apply whole_last;vm_compute;reflexivity].
  - split; [discriminate|vm_compute;auto].
Qed.
Theorem sender k m : Delivered trace Client 1 k m -> Generated trace Server 1 k m.
Proof. exact (delivered_said _ _ _ _ Client _ _ _ valid_run). Qed.
Theorem valid_response :
  response base (B "GET") 200 ok (events_of (kept_units Client 1 trace)).
Proof.
  rewrite shape. split; [exact valid_ok|]. split; [lia|]. split; [reflexivity|].
  exists [Head false hints;Head false hints],false,
    [Chunk false (B "h");Chunk false (B "i"); Head true etag].
  split; [reflexivity|]. split.
  - do 2 (constructor; [exists 103,hints;split; [reflexivity|split; [exact valid_hints|lia]]|]). constructor.
  - split; [apply Nonfinal,Nonfinal,LastTrailer,valid_etag|].
    split; [unfold trailer_free;lia|]. intros n [_ [_ F]]. inversion F;subst;reflexivity.
Qed.

Lemma first_only p e t n m i k d d' :
  issued_at p e t n i k d -> issued_at p e t m i k d' -> m <= n.
Proof.
  intros (u & S0 & _) (z & _ & N & _). destruct (Nat.le_gt_cases m n); [assumption|].
  exfalso. assert (A : S n <= m) by lia.
  pose proof (extends _ (skipn (S n) (firstn m t)) _ _ _ S0) as [r E].
  replace (firstn (S n) t) with (firstn (S n) (firstn m t)) in E
    by (rewrite firstn_firstn,Nat.min_l;auto).
  rewrite firstn_skipn,N in E. discriminate.
Qed.
Theorem unique p e t n m i k d d' :
  issued_at p e t n i k d -> issued_at p e t m i k d' -> n = m /\ d = d'.
Proof.
  intros A B. assert (E : n = m) by (apply Nat.le_antisymm; eapply first_only; eassumption).
  subst m. split; [reflexivity|]. destruct A as (u & _ & _ & _ & I), B as (v & _ & _ & _ & J).
  exact (suffix2 _ _ _ _ _ _ _ _ _ I J eq_refl).
Qed.
