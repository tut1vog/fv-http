(** * U2: the intermediary's read -> write step

    [CompCompose.Relay phi recv sent] is the premise of every chain
    theorem ([CompInst.h1_chain], [CompInst.h1_chain_ngx_hap],
    [E2E.h1_chain_full]): what the intermediary writes is, in order, a
    prefix of what it read, each through [phi].  Until now it was an
    assumption about the intermediary.  This file derives it from a model
    of the intermediary's loop and removes it from the nginx chain.

    - Generic ([Gen]): an intermediary whose state is the list of requests
      it has read and the list of writes it has made, with two steps --
      read one more request, or forward the next unforwarded one if its
      side check [ok] passes.  [relay_inv]: at every reachable state the
      writes are [fwd] of a prefix of the reads, in order; [relay_reach]:
      so [Relay] holds at every moment, for any interleaving of reads and
      forwards.  A request whose check fails blocks the rest: the
      intermediary never skips one.
    - nginx ([ngx_relay]): read with [NgxReq.ngx_req], forward with
      [Pair.ngx_fwd] (what [ngx_http_proxy_create_request] writes) while
      [Pair.ngx_fwd_ok] holds.  [ngx_relay_relay]: [Relay] between
      nginx's reads ([be_stream (be_ngx lim)]) and its writes;
      [ngx_relay_front]: every write is in [Pair.ngx_front], provided the
      chunk split [part] concatenates back.  [ngx_relay_steps]: the
      function is one run of the generic system.
    - The chain without the [Relay] premise: [ngx_hap_chain_relay],
      [ngx_rfc_chain_relay]: a front end writes [ws1] ([qw_ok]); nginx
      reads them and writes the bytes it really sends ([qstream_sp],
      "name: value" lines); HAProxy, or any RFC profile, behind it reads a
      prefix of the front end's requests.
    - [ngx_relay_part_needed]: the side condition on [part] cannot be
      dropped.  With a [part] that loses the content, [Relay] on the views
      still holds, but HAProxy reads content the front end never sent:
      [Relay] on views alone does not make a chain safe; the writes must
      also be in the class the next hop is faithful for. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun FwdSer H1Ser NgxReq HapReq ReqFwd ReqFwdDev Pair ReqFwdSp
  CompSpec CompCompose.
Import ListNotations.

(** ** Generic: an intermediary that reads, then forwards in order *)

Lemma firstn_snoc_nth {X} (l : list X) n i : nth_error l n = Some i -> firstn (S n) l = firstn n l ++ [i].
Proof.
  revert n. induction l as [|a l IH]; intros [|n] H; cbn in H; try discriminate.
  - injection H as ->. reflexivity.
  - change (a :: firstn (S n) l = a :: (firstn n l ++ [i])). rewrite (IH n H). reflexivity.
Qed.

Section Gen.
  Variables (I W V : Type).
  Variable view : I -> V.
  Variable wview : W -> V.
  Variable fwd : I -> W.
  Variable ok : I -> bool.
  Hypothesis Hfwd : forall i, wview (fwd i) = view i.

  Inductive RStep : list I * list W -> list I * list W -> Prop :=
  | RSRead rd sn i : RStep (rd, sn) (rd ++ [i], sn)
  | RSFwd rd sn i : nth_error rd (length sn) = Some i -> ok i = true -> RStep (rd, sn) (rd, sn ++ [fwd i]).

  Inductive RReach : list I * list W -> Prop :=
  | RR0 : RReach ([], [])
  | RRs s s' : RReach s -> RStep s s' -> RReach s'.

  Theorem relay_inv rd sn : RReach (rd, sn) -> length sn <= length rd /\ sn = map fwd (firstn (length sn) rd).
  Proof.
    intros H. change (length (snd (rd, sn)) <= length (fst (rd, sn)) /\
                      snd (rd, sn) = map fwd (firstn (length (snd (rd, sn))) (fst (rd, sn)))).
    generalize dependent (rd, sn). clear rd sn. intros s H.
    induction H as [|s s' Hr IH St]; [cbn; auto|].
    destruct St as [rd sn i|rd sn i Hn Ho]; cbn [fst snd] in *; destruct IH as [Hl He].
    - rewrite length_app. cbn. split; [lia|].
      rewrite firstn_app. replace (length sn - length rd) with 0 by lia. rewrite app_nil_r. exact He.
    - assert (Hlt : length sn < length rd) by (apply nth_error_Some; congruence).
      rewrite length_app. cbn. split; [lia|].
      rewrite Nat.add_1_r, (firstn_snoc_nth _ _ _ Hn), map_app, <- He. reflexivity.
  Qed.

  Lemma fwd_views l : Forall2 (fun z y => z = (fun v : V => v) y) (map wview (map fwd l)) (map view l).
  Proof. induction l as [|a l IH]; cbn [map]; constructor; [apply Hfwd|exact IH]. Qed.

  Corollary relay_reach rd sn : RReach (rd, sn) -> Relay (fun v => v) (map view rd) (map wview sn).
  Proof.
    intros H. destruct (relay_inv rd sn H) as [Hl He]. exists (length sn).
    rewrite length_map. split; [exact Hl|]. rewrite firstn_map.
    set (k := length sn) in *. rewrite He. apply fwd_views.
  Qed.
End Gen.

(** ** nginx *)

Definition chunked_of (fs : list field) : bool := negb (is_nil_list (field_values s_transfer_encoding fs)).

Fixpoint ngx_relay (lim : nat) (hostv : bytes) (buffering : bool) (part : bytes -> list bytes)
    (fuel : nat) (x : bytes) : list qwrite :=
  match fuel with
  | 0 => []
  | S f =>
      match ngx_req lim x with
      | NAccept m t _ fs b r _ =>
          if ngx_fwd_ok hostv m t fs
          then ngx_fwd hostv buffering part m t fs (chunked_of fs) b :: ngx_relay lim hostv buffering part f r
          else []
      | _ => []
      end
  end.

Definition is_prefix {X} (l1 l2 : list X) : Prop := exists k, l1 = firstn k l2.

Lemma ngx_fwd_view hostv buffering part m t fs ch b :
  qw_view (ngx_fwd hostv buffering part m t fs ch b) = (m, t, b).
Proof. unfold ngx_fwd. destruct (ch && negb buffering); reflexivity. Qed.

Lemma ngx_relay_prefix lim hostv buffering part fuel : forall x,
  is_prefix (map qw_view (ngx_relay lim hostv buffering part fuel x)) (be_stream (be_ngx lim) fuel x).
Proof.
  induction fuel as [|f IH]; intros x; [exists 0; reflexivity|].
  cbn [ngx_relay be_stream]. unfold be_ngx.
  destruct (ngx_req lim x) as [m t v fs b r c| |]; try (exists 0; reflexivity).
  destruct (ngx_fwd_ok hostv m t fs); [|exists 0; reflexivity].
  destruct (IH r) as [k Hk]. exists (S k). cbn [map firstn]. rewrite ngx_fwd_view, Hk. reflexivity.
Qed.

Lemma Forall2_eq_refl' {X} (l : list X) : Forall2 (fun z y => z = y) l l.
Proof. induction l; constructor; auto. Qed.

Lemma prefix_relay {X} (l1 l2 : list X) : is_prefix l1 l2 -> Relay (fun v => v) l2 l1.
Proof.
  intros [k ->]. destruct (Nat.le_gt_cases k (length l2)) as [Hle|Hgt].
  - exists k. split; [exact Hle|]. apply Forall2_eq_refl'.
  - exists (length l2). split; [lia|]. rewrite firstn_all2 by lia. rewrite firstn_all. apply Forall2_eq_refl'.
Qed.

Theorem ngx_relay_relay lim hostv buffering part fuel x :
  Relay (fun v => v) (be_stream (be_ngx lim) fuel x) (map qw_view (ngx_relay lim hostv buffering part fuel x)).
Proof. apply prefix_relay, ngx_relay_prefix. Qed.

Theorem ngx_relay_front lim hostv buffering part fuel x :
  (forall b, concat (part b) = b) -> Forall ngx_front (ngx_relay lim hostv buffering part fuel x).
Proof.
  intros Hp. revert x. induction fuel as [|f IH]; intros x; [constructor|].
  cbn [ngx_relay]. destruct (ngx_req lim x) as [m t v fs b r c| |]; try constructor.
  destruct (ngx_fwd_ok hostv m t fs) eqn:Ok; constructor; [|apply IH].
  exists hostv, buffering, part, m, t, fs, (chunked_of fs), b. auto.
Qed.

(** The function is one run of the generic system: read a request, then
    forward it, for each request in turn; the requests read are nginx's
    full reads (method, target, version, fields, content). *)
Definition nread := (bytes * bytes * list field * bytes)%type.

Definition nfwd (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (i : nread) : qwrite :=
  match i with (m, t, fs, b) => ngx_fwd hostv buffering part m t fs (chunked_of fs) b end.

Definition nok (hostv : bytes) (i : nread) : bool := match i with (m, t, fs, _) => ngx_fwd_ok hostv m t fs end.

Fixpoint ngx_reads (lim : nat) (hostv : bytes) (fuel : nat) (x : bytes) : list nread :=
  match fuel with
  | 0 => []
  | S f =>
      match ngx_req lim x with
      | NAccept m t _ fs b r _ => if ngx_fwd_ok hostv m t fs then (m, t, fs, b) :: ngx_reads lim hostv f r else []
      | _ => []
      end
  end.

Lemma ngx_relay_reads lim hostv buffering part fuel x :
  ngx_relay lim hostv buffering part fuel x = map (nfwd hostv buffering part) (ngx_reads lim hostv fuel x).
Proof.
  revert x. induction fuel as [|f IH]; intros x; [reflexivity|]. cbn [ngx_relay ngx_reads].
  destruct (ngx_req lim x) as [m t v fs b r c| |]; try reflexivity.
  destruct (ngx_fwd_ok hostv m t fs); [|reflexivity]. cbn [map]. rewrite IH. reflexivity.
Qed.

Lemma reach_interleave {I W} (fwd : I -> W) (ok : I -> bool) rd0 sn0 l :
  RReach I W fwd ok (rd0, sn0) -> length sn0 = length rd0 -> Forall (fun i => ok i = true) l ->
  RReach I W fwd ok (rd0 ++ l, sn0 ++ map fwd l).
Proof.
  intros H Hl Hok. revert rd0 sn0 H Hl. induction Hok as [|i l Hi _ IH]; intros rd0 sn0 H Hl.
  - rewrite !app_nil_r. exact H.
  - assert (H1 : RReach I W fwd ok (rd0 ++ [i], sn0)) by (eapply RRs; [exact H|constructor]).
    assert (H2 : RReach I W fwd ok (rd0 ++ [i], sn0 ++ [fwd i])).
    { eapply RRs; [exact H1|]. constructor; [|exact Hi]. rewrite Hl, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
    specialize (IH (rd0 ++ [i]) (sn0 ++ [fwd i]) H2). rewrite !length_app, Hl in IH.
    rewrite <- !app_assoc in IH. exact (IH eq_refl).
Qed.

Lemma ngx_reads_ok lim hostv fuel x : Forall (fun i => nok hostv i = true) (ngx_reads lim hostv fuel x).
Proof.
  revert x. induction fuel as [|f IH]; intros x; [constructor|]. cbn [ngx_reads].
  destruct (ngx_req lim x) as [m t v fs b r c| |]; try constructor.
  destruct (ngx_fwd_ok hostv m t fs) eqn:Ok; constructor; [exact Ok|apply IH].
Qed.

Theorem ngx_relay_steps lim hostv buffering part fuel x :
  RReach nread qwrite (nfwd hostv buffering part) (nok hostv)
    (ngx_reads lim hostv fuel x, ngx_relay lim hostv buffering part fuel x).
Proof.
  rewrite ngx_relay_reads.
  pose proof (reach_interleave (nfwd hostv buffering part) (nok hostv) [] [] _
                (RR0 nread qwrite (nfwd hostv buffering part) (nok hostv)) eq_refl (ngx_reads_ok lim hostv fuel x)) as H.
  exact H.
Qed.

(** ** The chain front -> nginx -> back end, without the [Relay] premise *)

Lemma is_prefix_trans {X} (a b c : list X) : is_prefix a b -> is_prefix b c -> is_prefix a c.
Proof. intros [k ->] [k' ->]. exists (min k k'). apply firstn_firstn. Qed.

Lemma Forall2_eq_self {X} (l : list X) : Forall2 eq l l.
Proof. induction l; constructor; auto. Qed.

Lemma is_prefix_prefix_by {X} (a c : list X) : is_prefix a c -> prefix_by eq a c.
Proof.
  intros [k ->]. destruct (Nat.le_gt_cases k (length c)) as [Hle|Hgt].
  - exists k. split; [exact Hle|]. apply Forall2_eq_self.
  - exists (length c). split; [lia|]. rewrite (firstn_all2 c) by lia. rewrite firstn_all. apply Forall2_eq_self.
Qed.

Lemma ex_firstn_prefix {X Y} (f : Y -> X) (l : list X) (ws : list Y) :
  (exists k, k <= length ws /\ l = map f (firstn k ws)) -> is_prefix l (map f ws).
Proof. intros (k & _ & ->). exists k. rewrite firstn_map. reflexivity. Qed.

Lemma chain_of_back be lim hostv buffering part fuel ws1 :
  Forall qw_ok ws1 ->
  (forall ws, Forall ngx_front ws -> exists k, k <= length ws /\ be_stream be fuel (qstream_sp ws) = map qw_view (firstn k ws)) ->
  (forall b, concat (part b) = b) ->
  prefix_by eq (be_stream be fuel (qstream_sp (ngx_relay lim hostv buffering part fuel (qstream ws1)))) (map qw_view ws1).
Proof.
  intros Hok Hback Hp. set (ws2 := ngx_relay lim hostv buffering part fuel (qstream ws1)).
  apply is_prefix_prefix_by.
  destruct (Hback ws2 (ngx_relay_front lim hostv buffering part fuel _ Hp)) as (k & _ & E2).
  rewrite E2.
  apply (is_prefix_trans _ (map qw_view ws2)); [exists k; rewrite firstn_map; reflexivity|].
  apply (is_prefix_trans _ (be_stream (be_ngx lim) fuel (qstream ws1))); [apply ngx_relay_prefix|].
  apply ex_firstn_prefix. destruct (pair_ngx_backend lim fuel ws1 Hok) as (k' & Hk' & E). eauto.
Qed.

Theorem ngx_hap_chain_relay lim hostv buffering part fuel ws1 :
  Forall qw_ok ws1 -> (forall b, concat (part b) = b) ->
  prefix_by eq (be_stream be_hap fuel (qstream_sp (ngx_relay lim hostv buffering part fuel (qstream ws1))))
    (map qw_view ws1).
Proof. intros H Hp. apply chain_of_back; [exact H| |exact Hp]. intros ws. apply pair_ngx_hap_sp. Qed.

Theorem ngx_rfc_chain_relay q lim hostv buffering part fuel ws1 :
  Forall qw_ok ws1 -> (forall b, concat (part b) = b) ->
  prefix_by eq (be_stream (be_spec q) fuel (qstream_sp (ngx_relay lim hostv buffering part fuel (qstream ws1))))
    (map qw_view ws1).
Proof. intros H Hp. apply chain_of_back; [exact H| |exact Hp]. intros ws. apply pair_ngx_rfc_sp. Qed.

(** ** The side condition on [part] is needed *)

Import String.StringSyntax.
Local Open Scope string_scope.

Lemma Forall2_eq_to {X} (l1 l2 : list X) : Forall2 eq l1 l2 -> l1 = l2.
Proof. induction 1; congruence. Qed.

Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.

Definition w_post : qwrite :=
  mkQw hex (s2b "POST") (s2b "/") [(s2b "Host", s2b "a"); (s2b "Transfer-Encoding", s2b "chunked")]
       (QChunk [s2b "x"] []) (s2b "x").

Definition lose (_ : bytes) : list bytes := [].

Theorem ngx_relay_part_needed :
  qw_ok w_post /\
  Relay (fun v => v) (be_stream (be_ngx 1000) 2 (qstream [w_post]))
        (map qw_view (ngx_relay 1000 (s2b "b") false lose 2 (qstream [w_post]))) /\
  be_stream be_hap 2 (qstream_sp (ngx_relay 1000 (s2b "b") false lose 2 (qstream [w_post]))) =
    [(s2b "POST", s2b "/", [])] /\
  map qw_view [w_post] = [(s2b "POST", s2b "/", s2b "x")] /\
  ~ prefix_by eq (be_stream be_hap 2 (qstream_sp (ngx_relay 1000 (s2b "b") false lose 2 (qstream [w_post]))))
      (map qw_view [w_post]).
Proof.
  assert (E : be_stream be_hap 2 (qstream_sp (ngx_relay 1000 (s2b "b") false lose 2 (qstream [w_post]))) =
              [(s2b "POST", s2b "/", [])]) by (vm_compute; reflexivity).
  split; [|split; [apply ngx_relay_relay|split; [exact E|split; [reflexivity|]]]].
  - split; [apply hex_hx_ok|]. split; [vm_compute; reflexivity|].
    cbn [qfr_ok qw_fs qw_fr qw_body]. vm_compute. repeat split; reflexivity.
  - rewrite E. intros Hp. apply prefix_by_k, Forall2_eq_to in Hp. vm_compute in Hp. discriminate Hp.
Qed.
