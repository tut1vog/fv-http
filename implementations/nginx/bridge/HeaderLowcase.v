(** * IR2-T6: [h->lowcase_key], from the C code

    [ngx_http_proxy_create_request] decides which client fields to drop by
    looking up [h->lowcase_key] in the hidden-headers hash, and
    [ImplConn.cwrite] took that key to be the lower-cased name
    ([ImplConn.t_lowcase], trusted item T6).  The key is filled in by
    [ngx_http_process_request_headers] (src/http/ngx_http_request.c):

      h->lowcase_key = ngx_pnalloc(r->pool, h->key.len);
      if (h->key.len == r->lowcase_index) {
          ngx_memcpy(h->lowcase_key, r->lowcase_header, h->key.len);
      } else {
          ngx_strlow(h->lowcase_key, h->key.data, h->key.len);
      }

    where [r->lowcase_header] and [r->lowcase_index] are what
    [ngx_http_parse_header_line] left ([SpecHeader.parse], VST-proven in
    fv-nginx: [lc], [idx]).

    - [parse_lowkey]: for every line the parser accepts with
      [invalid_header] clear, both branches give the same bytes:
      [lowcase_header[0 .. len)] is the name through the [lowcase] table
      whenever [len = lowcase_index] (which forces [len < 32]; longer
      names wrap the 32-byte buffer and take the [ngx_strlow] branch), and
      every byte of such a name is a letter, digit or [-], on which the
      table is [ngx_tolower].
    - [hcaller_lk]: [BridgeHeaders.hcaller] that also computes each kept
      field's [lowcase_key] the way the caller does; [hcaller_lk_eq]: the
      key of every field is [ImplConn.t_lowcase] of its name.

    - [c_keys], [c_keys_bridge] (AD2-04): the keys nginx computes for a
      buffer, from the C request-line model and [hcaller_lk]; on every
      request nginx commits they are the lower-cased names.  The
      implementation's write ([ImplConn.cwrite_k]) takes them.

    [ngx_strlow] is taken as its definition (a loop of [ngx_tolower],
    src/core/ngx_string.c); it has no VST proof here. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From NginxFV Require SpecHeader SpecRequestLine.
From FvNgxBridge Require ReqLineStep BridgeHeaders ImplDecide.
From FvHttp Require NgxHeaders.
Import ListNotations.

Module C := NginxFV.SpecHeader.
Module BH := FvNgxBridge.BridgeHeaders.
Module RL := NginxFV.SpecRequestLine.
Abbreviation zs := ReqLineStep.zs.

Local Open Scope Z_scope.

(** ** [ngx_strlow] *)

Definition tolower (c : Z) : Z := if (65 <=? c) && (c <=? 90) then c + 32 else c.
Definition strlow (l : list Z) : list Z := map tolower l.

Definition nz (c : Z) : bool := negb (C.lowc c =? 0).

Lemma lowc_tolower c : nz c = true -> C.lowc c = tolower c.
Proof.
  unfold nz, C.lowc, tolower. intros H.
  destruct ((65 <=? c) && (c <=? 90)); [reflexivity|].
  destruct ((97 <=? c) && (c <=? 122) || (48 <=? c) && (c <=? 57) || (c =? 45)); [reflexivity|].
  cbn in H. discriminate.
Qed.

Lemma strlow_lowc l : forallb nz l = true -> strlow l = map C.lowc l.
Proof.
  unfold strlow. induction l as [|c l IH]; [reflexivity|]. cbn [forallb map]. intros H.
  apply andb_true_iff in H as [H1 H2]. rewrite (lowc_tolower c H1), (IH H2). reflexivity.
Qed.

Lemma strlow_zs (y : bytes) : strlow (zs y) = zs (lower y).
Proof.
  unfold strlow, zs, ReqLineStep.zs, lower. induction y as [|b y IH]; [reflexivity|]. cbn [map].
  rewrite IH. f_equal. destruct b; reflexivity.
Qed.

(** ** The invariant of one call *)

Definition NameInv (s : list Z) (a b : Z) (m : C.pm) : Prop :=
  forallb nz (C.slice s a (b - a)) = true /\ C.idx m = (b - a) mod 32 /\
  (b - a < 32 -> firstn (Z.to_nat (b - a)) (C.lc m) = map C.lowc (C.slice s a (b - a))).

Definition HInv (s : list Z) (k : Z) (m : C.pm) : Prop :=
  0 <= C.idx m < 32 /\ length (C.lc m) = 32%nat /\
  match C.st m with
  | C.SStart | C.SIgnore | C.SHAlmost => True
  | C.SName => exists a, C.hns m = Some a /\ 0 <= a <= k /\ (C.inv m = Some 0 -> NameInv s a k m)
  | C.SSpBefore | C.SValue | C.SSpAfter | C.SAlmost =>
      exists a b, C.hns m = Some a /\ C.hne m = Some b /\ 0 <= a <= b /\ (C.inv m = Some 0 -> NameInv s a b m)
  end.

(** *** Lists *)

Lemma slice_snoc s a k : 0 <= a <= k -> k < Z.of_nat (length s) ->
  C.slice s a (k + 1 - a) = C.slice s a (k - a) ++ [nth (Z.to_nat k) s 0].
Proof.
  intros Ha Hk. unfold C.slice.
  replace (Z.to_nat (k + 1 - a)) with (S (Z.to_nat (k - a))) by lia.
  assert (G : forall (l : list Z) n, (n < length l)%nat -> firstn (S n) l = firstn n l ++ [nth n l 0]).
  { induction l as [|x l IH]; intros n Hn; cbn in *; [lia|].
    destruct n as [|n]; [reflexivity|]. cbn. f_equal. apply IH. lia. }
  rewrite G by (rewrite length_skipn; lia). f_equal. f_equal.
  rewrite nth_skipn. f_equal. lia.
Qed.

Lemma slice_one s k : 0 <= k < Z.of_nat (length s) -> C.slice s k (k + 1 - k) = [nth (Z.to_nat k) s 0].
Proof.
  intros Hk. replace (C.slice s k (k + 1 - k)) with (C.slice s k (k - k) ++ [nth (Z.to_nat k) s 0])
    by (symmetry; apply slice_snoc; lia).
  unfold C.slice. rewrite Z.sub_diag. reflexivity.
Qed.

Lemma length_upd l i x : (Z.to_nat i < length l)%nat -> 0 <= i -> length (C.upd l i x) = length l.
Proof.
  intros H Hi. unfold C.upd. rewrite length_app, length_firstn. cbn [length]. rewrite length_skipn.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia. lia.
Qed.

Lemma firstn_upd l i x : (Z.to_nat i < length l)%nat -> 0 <= i ->
  firstn (S (Z.to_nat i)) (C.upd l i x) = firstn (Z.to_nat i) l ++ [x].
Proof.
  intros H Hi. unfold C.upd. rewrite firstn_app, length_firstn.
  replace (Nat.min (Z.to_nat i) (length l)) with (Z.to_nat i) by lia.
  rewrite firstn_firstn. replace (Nat.min (S (Z.to_nat i)) (Z.to_nat i)) with (Z.to_nat i) by lia.
  replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia. reflexivity.
Qed.

Lemma nameinv_keep s a b m m' : NameInv s a b m -> C.idx m' = C.idx m -> C.lc m' = C.lc m -> NameInv s a b m'.
Proof. unfold NameInv. intros (F & I & P) E1 E2. rewrite E1, E2. auto. Qed.

Ltac keep_name Hn :=
  first [ assumption
        | let Hv := fresh "Hv" in intros Hv;
          match type of Hn with _ -> NameInv ?s0 ?a0 ?b0 ?m0 =>
            apply (nameinv_keep s0 a0 b0 m0); [apply Hn; exact Hv|reflexivity|reflexivity] end ].

(** *** One byte *)

Ltac fields := cbn [C.st C.hns C.hne C.hvs C.hve C.inv C.idx C.lc C.hsh C.set_st C.set_inv C.set_hns
                    C.set_hne C.set_hvs C.set_hve C.first C.push C.reset] in *.

Lemma step_inv s k c m m' : 0 <= k < Z.of_nat (length s) -> c = nth (Z.to_nat k) s 0 ->
  HInv s k m -> C.step false false s k c m = C.RCont m' -> HInv s (k + 1) m'.
Proof.
  intros Hk Hc (Hi & Hl & H) S. unfold C.step in S.
  destruct (C.st m) eqn:Q.
  - (* start *)
    destruct (c =? 13) eqn:E13; [injection S as <-; unfold HInv; fields; rewrite ?Q; auto|].
    destruct (c =? 10) eqn:E10; [discriminate S|].
    destruct (negb (C.lowc c =? 0)) eqn:Ez.
    + injection S as <-. unfold HInv; fields; rewrite ?Q. split; [lia|]. split.
      { rewrite length_upd; [exact Hl|lia|lia]. }
      exists k. split; [reflexivity|]. split; [lia|]. intros _. unfold NameInv.
      rewrite slice_one by lia. rewrite <- Hc. split; [cbn; rewrite andb_true_r; exact Ez|]. split.
      * replace (k + 1 - k) with 1 by lia. reflexivity.
      * intros _. replace (Z.to_nat (k + 1 - k)) with 1%nat by lia.
        cbn [C.lc C.first C.set_st C.set_inv C.set_hns].
        change 1%nat with (S (Z.to_nat 0)). rewrite firstn_upd by lia. reflexivity.
    + destruct (c =? 95); [injection S as <-; unfold HInv; fields; rewrite ?Q; (split; [lia|]); (split; [exact Hl|]);
                            exists k; (split; [reflexivity|]); (split; [lia|]); discriminate|].
      destruct ((c <=? 32) || (c =? 127) || (c =? 58)); [discriminate S|].
      injection S as <-. unfold HInv; fields; rewrite ?Q. split; [lia|]. split; [exact Hl|].
      exists k. split; [reflexivity|]. split; [lia|]. discriminate.
  - (* name *)
    destruct H as (a & Ha & Hak & Hn).
    destruct (negb (C.lowc c =? 0)) eqn:Ez.
    + injection S as <-. unfold HInv; fields; rewrite ?Q.
      split; [apply Z.mod_pos_bound; lia|]. split; [rewrite length_upd; [exact Hl|lia|lia]|].
      exists a. split; [exact Ha|]. split; [lia|]. intros Hv.
      unfold NameInv in Hn. destruct (Hn Hv) as (F & I & P). unfold NameInv. cbn [C.idx C.lc C.push]. rewrite slice_snoc by lia. rewrite <- Hc.
      split; [rewrite forallb_app, F; cbn [forallb andb]; rewrite andb_true_r; unfold nz; exact Ez|]. split.
      * rewrite I. replace (k + 1 - a) with ((k - a) + 1) by lia.
        rewrite Z.add_mod_idemp_l by lia. reflexivity.
      * intros L. assert (L' : k - a < 32) by lia.
        assert (I' : C.idx m = k - a) by (rewrite I; apply Z.mod_small; lia).
        rewrite I'. replace (Z.to_nat (k + 1 - a)) with (S (Z.to_nat (k - a))) by lia.
        rewrite firstn_upd by lia. rewrite (P L'), map_app. reflexivity.
    + destruct (c =? 95); [injection S as <-; unfold HInv; fields; rewrite ?Q; (split; [lia|]); (split; [exact Hl|]);
                            exists a; (split; [exact Ha|]); (split; [lia|]); discriminate|].
      destruct (c =? 58).
      * injection S as <-. unfold HInv; fields; rewrite ?Q. split; [lia|]. split; [exact Hl|].
        exists a, k. split; [exact Ha|]. split; [reflexivity|]. split; [lia|]. exact Hn.
      * cbn [andb] in S. rewrite andb_false_r in S.
        destruct ((c <=? 32) || (c =? 127)); [discriminate S|].
        injection S as <-. unfold HInv; fields; rewrite ?Q. split; [lia|]. split; [exact Hl|].
        exists a. split; [exact Ha|]. split; [lia|]. discriminate.
  - (* space before value *)
    destruct H as (a & b & Ha & Hb & Hab & Hn).
    repeat match type of S with context [if ?e then _ else _] => destruct e end;
      try discriminate S; injection S as <-; unfold HInv; fields; rewrite ?Q;
      (split; [lia|]); (split; [exact Hl|]);
      exists a, b; (split; [assumption|]); (split; [assumption|]); (split; [lia|]); keep_name Hn.
  - destruct H as (a & b & Ha & Hb & Hab & Hn).
    repeat match type of S with context [if ?e then _ else _] => destruct e end;
      try discriminate S; injection S as <-; unfold HInv; fields; rewrite ?Q;
      (split; [lia|]); (split; [exact Hl|]);
      exists a, b; (split; [assumption|]); (split; [assumption|]); (split; [lia|]); keep_name Hn.
  - destruct H as (a & b & Ha & Hb & Hab & Hn).
    repeat match type of S with context [if ?e then _ else _] => destruct e end;
      try discriminate S; injection S as <-; unfold HInv; fields; rewrite ?Q;
      (split; [lia|]); (split; [exact Hl|]);
      exists a, b; (split; [assumption|]); (split; [assumption|]); (split; [lia|]); keep_name Hn.
  - (* ignore *)
    repeat match type of S with context [if ?e then _ else _] => destruct e end;
      injection S as <-; unfold HInv; fields; rewrite ?Q; auto.
  - destruct H as (a & b & Ha & Hb & Hab & Hn).
    repeat match type of S with context [if ?e then _ else _] => destruct e end;
      try discriminate S; injection S as <-; unfold HInv; fields; rewrite ?Q;
      (split; [lia|]); (split; [exact Hl|]);
      exists a, b; (split; [assumption|]); (split; [assumption|]); (split; [lia|]); keep_name Hn.
  - repeat match type of S with context [if ?e then _ else _] => destruct e end; discriminate S.
Qed.

(** At the LF that ends a line: the name facts are there. *)
Lemma done_inv s k c m m' : HInv s k m -> C.step false false s k c m = C.RDone m' ->
  0 <= C.idx m' < 32 /\ length (C.lc m') = 32%nat /\
  exists a b, C.hns m' = Some a /\ C.hne m' = Some b /\ 0 <= a <= b /\ (C.inv m' = Some 0 -> NameInv s a b m').
Proof.
  intros (Hi & Hl & H) S. unfold C.step in S.
  destruct (C.st m) eqn:Q.
  all: try (destruct H as (a & b & Ha & Hb & Hab & Hn);
            repeat match type of S with context [if ?e then _ else _] => destruct e end;
            try discriminate S; injection S as <-; fields;
            (split; [lia|]); (split; [exact Hl|]);
            exists a, b; (split; [assumption|]); (split; [assumption|]); (split; [lia|]); keep_name Hn).
  all: repeat match type of S with context [if ?e then _ else _] => destruct e end; try discriminate S.
  all: rewrite ?andb_false_r in S; discriminate S.
Qed.

Lemma skipn_nth_cons (l : list Z) n : (n < length l)%nat -> skipn n l = nth n l 0 :: skipn (S n) l.
Proof.
  revert l. induction n as [|n IH]; intros [|x l] H; cbn in *; try lia; auto.
  apply IH. lia.
Qed.

Lemma run_inv s : forall l k m, HInv s k m -> 0 <= k -> l = skipn (Z.to_nat k) s ->
  match C.run false false s k l m with
  | C.ODone _ m' => 0 <= C.idx m' < 32 /\ length (C.lc m') = 32%nat /\
      exists a b, C.hns m' = Some a /\ C.hne m' = Some b /\ 0 <= a <= b /\ (C.inv m' = Some 0 -> NameInv s a b m')
  | _ => True
  end.
Proof.
  induction l as [|c l IH]; intros k m H Hk El; [exact I|]. cbn [C.run].
  assert (Hks : k < Z.of_nat (length s)).
  { destruct (Z.lt_ge_cases k (Z.of_nat (length s))) as [L|L]; [exact L|].
    rewrite skipn_all2 in El by lia. discriminate El. }
  assert (Hc : c = nth (Z.to_nat k) s 0).
  { rewrite (skipn_nth_cons s (Z.to_nat k)) in El by lia. injection El as -> _. reflexivity. }
  destruct (C.step false false s k c m) as [m'|m'|m'|m'] eqn:S; try exact I.
  - apply (IH (k + 1) m'); [exact (step_inv s k c m m' ltac:(lia) Hc H S)|lia|].
    rewrite (skipn_nth_cons s (Z.to_nat k)) in El by lia. injection El as _ ->.
    replace (Z.to_nat (k + 1)) with (Datatypes.S (Z.to_nat k)) by lia. reflexivity.
  - exact (done_inv s k c m m' H S).
Qed.

Lemma run_done_ge s : forall l k m k' m', C.run false false s k l m = C.ODone k' m' -> k <= k'.
Proof.
  induction l as [|c l IH]; intros k m k' m' E; cbn [C.run] in E; [discriminate E|].
  destruct (C.step false false s k c m) as [m1|m1|m1|m1]; try discriminate E.
  - apply IH in E. lia.
  - injection E as <- _. lia.
Qed.

(** ** One call *)

(** What the caller stores in [h->lowcase_key]. *)
Definition c_lowkey (s : list Z) (m : C.pm) : list Z :=
  match C.hns m, C.hne m with
  | Some a, Some b => if (b - a =? C.idx m) then firstn (Z.to_nat (b - a)) (C.lc m) else strlow (C.slice s a (b - a))
  | _, _ => []
  end.

Theorem parse_lowkey s pos k m : 0 <= pos -> C.parse false false s pos C.fresh = C.ODone k m -> C.inv m = Some 0 ->
  exists a b, C.hns m = Some a /\ C.hne m = Some b /\ c_lowkey s m = strlow (C.slice s a (b - a)) /\ pos <= k.
Proof.
  intros Hp E Hv. unfold C.parse in E.
  assert (H0 : HInv s pos C.fresh).
  { unfold HInv, C.fresh, C.init. cbn [C.idx C.lc C.st]. split; [lia|]. split; [reflexivity|exact I]. }
  pose proof (run_inv s _ pos C.fresh H0 Hp eq_refl) as R. rewrite E in R.
  pose proof (run_done_ge s _ _ _ _ _ E) as Hk.
  destruct R as (Hi & Hl & a & b & Ha & Hb & Hab & Hn).
  destruct (Hn Hv) as (F & I & P).
  exists a, b. split; [exact Ha|]. split; [exact Hb|]. split; [|exact Hk].
  unfold c_lowkey. rewrite Ha, Hb. destruct (Z.eqb_spec (b - a) (C.idx m)) as [Eq|Ne]; [|reflexivity].
  assert (L : b - a < 32) by lia.
  rewrite (P L), (strlow_lowc _ F). reflexivity.
Qed.

(** ** The caller *)

Inductive hlres := HLDone (fs : list (list Z * list Z * list Z)) (rest : list Z) | HLErr | HLMore.

Fixpoint hcaller_lk (fuel : nat) (s : list Z) (pos : Z) : hlres :=
  match fuel with
  | O => HLMore
  | Datatypes.S f =>
      match C.parse false false s pos C.fresh with
      | C.ODone k m =>
          match C.hns m, C.hne m, C.hvs m, C.hve m, C.inv m with
          | Some a, Some b, Some c, Some d, Some z =>
              if (z =? 0)%Z then
                match hcaller_lk f s (k + 1) with
                | HLDone fs r => HLDone ((C.slice s a (b - a), C.slice s c (d - c), c_lowkey s m) :: fs) r
                | o => o
                end
              else hcaller_lk f s (k + 1)
          | _, _, _, _, _ => HLErr
          end
      | C.OHDone k _ => HLDone [] (skipn (Z.to_nat (k + 1)) s)
      | C.OAgain _ => HLMore
      | C.OInval _ => HLErr
      end
  end.

Definition with_key (o : BH.hcres) : hlres :=
  match o with
  | BH.HCDone fs r => HLDone (map (fun f => (fst f, snd f, strlow (fst f))) fs) r
  | BH.HCErr => HLErr
  | BH.HCMore => HLMore
  end.

Theorem hcaller_lk_eq fuel : forall s pos, 0 <= pos -> hcaller_lk fuel s pos = with_key (BH.hcaller fuel s pos).
Proof.
  induction fuel as [|f IH]; intros s pos Hp; [reflexivity|].
  cbn [hcaller_lk BH.hcaller].
  destruct (C.parse false false s pos C.fresh) as [m|k m|k m|m] eqn:E; try reflexivity.
  destruct (C.hns m) as [a|] eqn:Ea; destruct (C.hne m) as [b|] eqn:Eb; destruct (C.hvs m) as [c|];
    destruct (C.hve m) as [d|]; destruct (C.inv m) as [z|] eqn:Ez; try reflexivity.
  destruct (Z.eqb_spec z 0) as [->|Hz].
  - destruct (parse_lowkey s pos k m Hp E Ez) as (a' & b' & Ha & Hb & Hk & Hle).
    rewrite Ea in Ha. injection Ha as <-. rewrite Eb in Hb. injection Hb as <-.
    rewrite (IH s (k + 1) ltac:(lia)). rewrite Hk.
    destruct (BH.hcaller f s (k + 1)); reflexivity.
  - pose proof (run_done_ge s _ _ _ _ _ E). apply IH. lia.
Qed.

(** On the request headers: each kept field's [lowcase_key] is the
    lower-cased name ([ImplConn.t_lowcase]). *)
Corollary hcaller_lowcase x fs r :
  hcaller_lk (Datatypes.S (Datatypes.S (length x))) (zs x) 0 = HLDone fs r ->
  Forall (fun e => snd e = zs (lower (ImplDecide.bs (fst (fst e))))) fs.
Proof.
  rewrite hcaller_lk_eq by lia. rewrite BH.headers_bridge.
  destruct (NgxHeaders.ngx_headers x) as [fs0 r0| |]; cbn [BH.lift with_key]; try discriminate.
  intros H. injection H as <- _. rewrite map_map. apply Forall_map. apply Forall_forall.
  intros f _. cbn [fst snd]. rewrite ImplDecide.bs_zs, strlow_zs. reflexivity.
Qed.

(** ** AD2-04: the keys of a committed request *)

(** The [lowcase_key]s nginx computes for the fields of the request in
    [s]: the request line parsed by the C code ([SpecRequestLine.parse]),
    then [hcaller_lk] on the bytes after it (no fields for HTTP/0.9). *)
Definition c_keys (s : list Z) : list (list Z) :=
  let r := RL.parse s 0 RL.fresh in
  match RL.r_pos r, RL.r_version r with
  | Some k, Some ver =>
      if ver <? 1000 then []
      else
        let s1 := skipn (Z.to_nat k) s in
        match hcaller_lk (Datatypes.S (Datatypes.S (length s1))) s1 0 with
        | HLDone fs _ => map snd fs
        | _ => []
        end
  | _, _ => []
  end.

(** On every request nginx commits, the keys it computed are, field by
    field, the lower-cased names of the fields the decision returns. *)
Theorem c_keys_bridge early x q r c : ImplDecide.c_req early (zs x) = ImplDecide.CAcc q r c ->
  c_keys (zs x) = map (fun f => zs (lower (ImplDecide.bs (fst f)))) (ImplDecide.c_fs q).
Proof.
  unfold ImplDecide.c_req, c_keys. cbv zeta.
  destruct (RL.r_rc (RL.parse (zs x) 0 RL.fresh) =? RL.NGX_AGAIN); [discriminate|].
  destruct (negb (RL.r_rc (RL.parse (zs x) 0 RL.fresh) =? RL.NGX_OK)); [discriminate|].
  destruct (RL.r_pos (RL.parse (zs x) 0 RL.fresh)) as [k|]; [|discriminate].
  destruct (RL.r_version (RL.parse (zs x) 0 RL.fresh)) as [ver|]; [|discriminate].
  destruct (RL.s_rs (RL.r_st (RL.parse (zs x) 0 RL.fresh))), (RL.s_me (RL.r_st (RL.parse (zs x) 0 RL.fresh)));
    try discriminate.
  destruct (negb (ImplDecide.c_host_ok (zs x) (RL.r_st (RL.parse (zs x) 0 RL.fresh)))); [discriminate|].
  destruct (ver <? 1000).
  { intros H. injection H as <- _ _. reflexivity. }
  assert (Es : skipn (Z.to_nat k) (zs x) = zs (skipn (Z.to_nat k) x))
    by (unfold zs, ReqLineStep.zs; rewrite skipn_map; reflexivity).
  rewrite Es. rewrite hcaller_lk_eq by lia.
  replace (length (zs (skipn (Z.to_nat k) x))) with (length (skipn (Z.to_nat k) x))
    by (unfold zs, ReqLineStep.zs; rewrite length_map; reflexivity).
  rewrite BH.headers_bridge.
  destruct (NgxHeaders.ngx_headers (skipn (Z.to_nat k) x)) as [fs0 r0| |]; cbn [BH.lift with_key]; try discriminate.
  match goal with |- context [ImplDecide.t_handle ?l] => destruct (ImplDecide.t_handle l) end; [|discriminate].
  match goal with |- context [if negb ?b then _ else _] => destruct (negb b) end; [discriminate|].
  match goal with |- context [ImplDecide.c_read_body ?a ?b] => destruct (ImplDecide.c_read_body a b) end;
    try discriminate.
  intros H. injection H as <- _ _. cbn [ImplDecide.c_fs].
  rewrite !map_map. apply map_ext. intros f. cbn [fst snd]. rewrite ImplDecide.bs_zs, strlow_zs. reflexivity.
Qed.
