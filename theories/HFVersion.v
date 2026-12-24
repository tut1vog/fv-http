(** * HF-II-B, protocol versions (HF57, RFC 9110 §2.5, §6.2)

    What a client puts in a request ([ClientVersion]) and a server in a
    response ([ServerVersion]), given the versions each conforms to; and
    how a recipient reads a minor version it does not know ([ReadAs]).
    The messages of HF have version 1.1, which these allow
    ([client_version], [server_version]), and the readers of HTTP/1.1 make
    no difference between minor versions from 1 on ([later_minor]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser Conditional Range Cache Origin Server ClientReq HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFTarget HFClient HFTurn HFCheck HFReceive.
Import ListNotations.

Definition version := (nat * nat)%type.
Definition VLe (v w : version) : Prop := fst v < fst w \/ (fst v = fst w /\ snd v <= snd w).
Lemma vle_refl v : VLe v v.
Proof. right. split; [reflexivity|apply Nat.le_refl]. Qed.
Lemma vle_antisym v w : VLe v w -> VLe w v -> v = w.
Proof. destruct v, w. unfold VLe. cbn. intros H K. f_equal; lia. Qed.
Lemma vle_total v w : VLe v w \/ VLe w v.
Proof. destruct v, w. unfold VLe. cbn. lia. Qed.
Lemma vle_trans u v w : VLe u v -> VLe v w -> VLe u w.
Proof. destruct u, v, w. unfold VLe. cbn. lia. Qed.

(** [v] is the highest of [mine] whose major version is at most [top];
    without [top] there is no bound. *)
Definition below (top : option nat) (v : version) : Prop := match top with Some k => fst v <= k | None => True end.
Definition Highest (mine : list version) (top : option nat) (v : version) : Prop :=
  In v mine /\ below top v /\ forall w, In w mine -> below top w -> VLe w v.
Theorem highest_unique mine top v w : Highest mine top v -> Highest mine top w -> v = w.
Proof. intros (I & B & M) (J & C & N). apply vle_antisym; auto. Qed.
Theorem highest_exists mine top : (exists v, In v mine /\ below top v) -> exists v, Highest mine top v.
Proof.
  induction mine as [|u l IH]; intros (v & I & B); [destruct I|].
  assert (D : below top u \/ ~ below top u) by (destruct top as [k|]; cbn; lia).
  assert (E : (exists w, In w l /\ below top w) \/ ~ exists w, In w l /\ below top w).
  { clear. induction l as [|a l [(w & I & B)|N]]; [right; intros (w & [] & _)|left; exists w; split; [right; exact I|exact B]|].
    assert (D : below top a \/ ~ below top a) by (destruct top as [k|]; cbn; lia).
    destruct D as [D|D]; [left; exists a; split; [left; reflexivity|exact D]|right; intros (w & [<-|I] & B); [auto|apply N; eauto]]. }
  destruct E as [E|E].
  - destruct (IH E) as (w & I' & B' & M). destruct D as [D|D].
    + destruct (vle_total u w) as [L|L].
      * exists w. split; [right; exact I'|]. split; [exact B'|]. intros x [<-|X] Y; auto.
      * exists u. split; [left; reflexivity|]. split; [exact D|]. intros x [<-|X] Y; [apply vle_refl|exact (vle_trans _ _ _ (M x X Y) L)].
    + exists w. split; [right; exact I'|]. split; [exact B'|]. intros x [<-|X] Y; [contradiction|auto].
  - destruct I as [<-|I]; [|exfalso; apply E; eauto]. exists u. split; [left; reflexivity|]. split; [exact B|]. intros x [<-|X] Y; [apply vle_refl|exfalso; apply E; eauto].
Qed.

(** ** The client

    [server]: the highest major version the server supports, if known.
    [broken]: the client has made a normal request, and the status code or
    the fields of the answer showed that the server mishandles higher
    versions; only then may it send a lower one. *)
Record ClientVersion (lv : level) (mine : list version) (server : option nat) (broken : bool) (v : version) : Prop := mkCV {
  cv_own : In v mine;
  cv_high : lv = Should -> broken = false -> (exists w, In w mine /\ below server w) -> Highest mine server v
}.
(** ** The server: [asked] is the version of the request.  Not even for a
    request it refuses does it send a version it does not conform to. *)
Record ServerVersion (lv : level) (mine : list version) (asked v : version) : Prop := mkSV {
  sv_own : In v mine;
  sv_high : lv = Should -> (exists w, In w mine /\ fst w <= fst asked) -> Highest mine (Some (fst asked)) v
}.
Theorem client_version_exists mine server broken : mine <> [] -> exists v, ClientVersion Should mine server broken v.
Proof.
  destruct mine as [|u l]; [congruence|]. intros _.
  assert (D : (exists w, In w (u :: l) /\ below server w) \/ ~ exists w, In w (u :: l) /\ below server w).
  { generalize (u :: l). clear. induction l as [|a l [(w & I & B)|N]]; [right; intros (w & [] & _)|left; exists w; split; [right; exact I|exact B]|].
    assert (D : below server a \/ ~ below server a) by (destruct server as [k|]; cbn; lia).
    destruct D as [D|D]; [left; exists a; split; [left; reflexivity|exact D]|right; intros (w & [<-|I] & B); [auto|apply N; eauto]]. }
  destruct D as [D|D]; [destruct (highest_exists _ _ D) as (v & H); exists v; split; [apply H|auto]|exists u; split; [left; reflexivity|contradiction]].
Qed.
Theorem server_version_exists mine asked : mine <> [] -> exists v, ServerVersion Should mine asked v.
Proof. intros N. destruct (client_version_exists mine (Some (fst asked)) false N) as (v & [I H]). exists v. split; [exact I|]. intros S E. exact (H S eq_refl E). Qed.

(** The messages of HF are those of peers that speak HTTP/1.1 and
    perhaps 1.0. *)
Definition one_x (mine : list version) : Prop := In (1, 1) mine /\ forall w, In w mine -> VLe w (1, 1).
Theorem client_version lv c q mine server broken : ClientReq lv c q -> one_x mine -> below server (1, 1) -> ClientVersion Should mine server broken (req_version q).
Proof.
  intros (C & _) [I M] B. assert (V : req_version q = (1, 1)).
  { apply client_ok_ser in C. unfold ser_ok in C. rewrite !andb_true_iff in C. destruct C as [[[[[[[[[[_ _] _] X] Y] _] _] _] _] _] _].
    apply Nat.eqb_eq in X, Y. destruct (req_version q). cbn in X, Y. congruence. }
  rewrite V. split; [exact I|]. intros _ _ _. split; [exact I|]. split; [exact B|]. intros w W _. exact (M w W).
Qed.
Theorem server_version r w mine asked : Writes r w -> one_x mine -> 1 <= fst asked -> ServerVersion Should mine asked (rsp_version w).
Proof. intros (V & _) [I M] A. rewrite V. split; [exact I|]. intros _ _. split; [exact I|]. split; [exact A|]. intros x X _. exact (M x X). Qed.
(** A 1.0 request is answered with 1.1, not with 1.0. *)
Example answer_to_10 : ServerVersion Should [(1, 0); (1, 1); (2, 0)] (1, 0) (1, 1) /\ ~ ServerVersion Should [(1, 0); (1, 1); (2, 0)] (1, 0) (1, 0) /\
  ~ ServerVersion Must [(1, 0); (1, 1)] (2, 0) (2, 0).
Proof.
  assert (H : Highest [(1, 0); (1, 1); (2, 0)] (Some 1) (1, 1)).
  { split; [right; left; reflexivity|]. split; [cbn; lia|]. intros w W B. cbn in W, B. destruct W as [<-|[<-|[<-|[]]]]; unfold VLe; cbn in *; lia. }
  split; [split; [apply H|intros _ _; exact H]|]. split.
  - intros [_ G]. specialize (G eq_refl). assert (X : (1, 0) = (1, 1)); [|discriminate X]. apply (highest_unique _ _ _ _ (G ltac:(exists (1, 1); split; [right; left; reflexivity|cbn; lia])) H).
  - intros [G _]. cbn in G. destruct G as [G|[G|[]]]; discriminate G.
Qed.

(** ** The recipient

    A minor version above those it knows within a major version it
    implements SHOULD be processed as the highest it conforms to. *)
Definition ReadAs (mine : list version) (got v : version) : Prop :=
  (In got mine /\ v = got) \/
  (In v mine /\ fst v = fst got /\ (forall w, In w mine -> fst w = fst got -> snd w <= snd v) /\ snd v < snd got).
Theorem read_as_unique mine got v w : ReadAs mine got v -> ReadAs mine got w -> v = w.
Proof.
  intros [[I ->]|(I & E & M & L)] [[J ->]|(J & F & N & K)]; [reflexivity| | |].
  - specialize (N _ I eq_refl). lia.
  - specialize (M _ J eq_refl). lia.
  - specialize (M _ J F). specialize (N _ I E). destruct v, w. cbn in *. f_equal; lia.
Qed.
Example read_12 : ReadAs [(1, 0); (1, 1)] (1, 2) (1, 1).
Proof. right. split; [right; left; reflexivity|]. split; [reflexivity|]. split; [|cbn; lia]. intros w [<-|[<-|[]]] _; cbn; lia. Qed.

(** What HTTP/1.1 decides by the minor version is the same for all of
    them from 1 on: persistence, Host, and the length of the body. *)
Theorem later_minor k fs : 1 <= k -> persistent k fs = persistent 1 fs /\ host_ok k fs = host_ok 1 fs /\
  (forall p x b tr y f, Body p k fs x b tr y f <-> Body p 1 fs x b tr y f) /\
  (forall p eof m st x b tr y c, RBody p eof m st k fs x b tr y c <-> RBody p eof m st 1 fs x b tr y c).
Proof.
  intros L. destruct k as [|k]; [lia|]. split; [reflexivity|]. split; [reflexivity|].
  assert (T : forall p, (S k = 0 -> te_in_http10 p = true) <-> (1 = 0 -> te_in_http10 p = true)) by (intros; split; discriminate).
  assert (B : forall p x b tr y f, Body p (S k) fs x b tr y f <-> Body p 1 fs x b tr y f).
  { intros. split; intros H; inversion H; subst.
    - change (S k =? 0) with (1 =? 0). eapply B_chunked; eauto. discriminate.
    - eapply B_length; eauto.
    - apply B_none; assumption.
    - change (1 =? 0) with (S k =? 0). eapply B_chunked; eauto. discriminate.
    - eapply B_length; eauto.
    - apply B_none; assumption. }
  split; [exact B|]. intros. unfold TeClose in *.
  split; intros H; inversion H; subst; try (apply RB_tunnel; assumption); try (apply RB_nobody; assumption); try (apply RB_eof; auto; fail);
    try (apply RB_te_close; auto; unfold TeClose in *; rewrite ?T in *; tauto); eapply RB_framed; eauto; apply B; assumption.
Qed.
