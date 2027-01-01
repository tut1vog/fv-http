(** * FS84 (file FactRead): what HF reads off the octets of one connection

    Here no implementation is named, and no account of one.  A connection of
    HF ([HFXRun.XRun]) is compared with plain data: the texts of the requests
    [qu], and rows, each of which has a number, a text and if it is a final
    response.  The premises are about octets, and about how far each end has
    come, and nothing else:

    - the requests of the client are the octets [qtext qu];
    - the server has written the octets [w], and they are the beginning of
      the texts of the rows, one behind the other;
    - each row by itself is a response by RFC 9112 to the request of its
      number ([Rows]).

    No tag, source, number or end is taken over from the rows into the
    connection: the connection has its own, by its own reading.  Shown is
    that these are the same.

    - [reads_requests]: where each request begins and ends;
    - [rows_once]: two readings of the same octets have the same texts at
      the same places as far as the octets go.  Of the text that is under way
      only its beginning and its number are the same;
    - [reads_rows]: so for the responses of the connection against the rows;
    - [reads_source]: and for the source of each octet by the server's own
      book ([TRBook.bk_back]);
    - [reads_files]: what the client has read, if it has read as far;
    - [reads_cut], [reads_bound]: what the server has taken, or holds to be a
      request;
    - [reads_numbered]: and under which number.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response RRole HFOctets HFServerRead HFClientRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRSafe TRBook TRPledge TRHop TRShape TRNumber TRFound TRSettled TRAcross HSDInterp HSDBound HSDH1 HSDH1Frame HSDEndsH HSDStraight FSCandAsk.
From FvHttp Require TRStandard HFDuplex.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Octets *)
Lemma front_cases (w u T z v S z' : bytes) : u ++ T = w ++ z -> v ++ S = w ++ z' -> len u <= len w -> (exists y, v = u ++ y) \/ exists y, u = v ++ y.
Proof.
  intros A B L. assert (Ew : exists l, w = u ++ l).
  { destruct (app_eq_app _ _ _ _ A) as (l & [(E & _)|(E & _)]); [|eauto]. exists []. subst u. rewrite length_app in L. destruct l; [now rewrite !app_nil_r|cbn in L; lia]. }
  destruct Ew as (l & ->). rewrite <- app_assoc in B. destruct (app_eq_app _ _ _ _ B) as (y & [(E & _)|(E & _)]); eauto.
Qed.

(** ** The requests *)
Lemma texts_once : forall (l l' : list (request * bytes)),
  Forall (fun x => exists cl, ReqOctets strict (snd x) (fst x) cl) l -> Forall (fun x => exists cl, ReqOctets strict (snd x) (fst x) cl) l' ->
  concat (map snd l) = concat (map snd l') -> map snd l = map snd l' /\ Forall2 (fun x y => req_sim (fst x) (fst y)) l l'.
Proof.
  assert (Ne : forall u q cl, ReqOctets strict u q cl -> u <> []) by (intros u q cl H; exact (proj1 H)).
  induction l as [|[q u] l IH]; intros [|[q' u'] l'] F F' E; cbn [map concat snd fst] in *.
  - split; [reflexivity|constructor].
  - inversion F' as [|? ? (cl & H) _]; subst. symmetry in E. apply app_eq_nil in E as [E _]. destruct (Ne _ _ _ H E).
  - inversion F as [|? ? (cl & H) _]; subst. apply app_eq_nil in E as [E _]. destruct (Ne _ _ _ H E).
  - inversion F as [|? ? (cl & H) Fl]; subst. inversion F' as [|? ? (cl' & H') Fl']; subst. cbn [fst snd] in *.
    destruct (req_one_cut _ _ _ _ _ _ _ _ _ (proj2 H (concat (map snd l))) ltac:(rewrite E; exact (proj2 H' (concat (map snd l'))))) as (Er & Sq).
    rewrite Er in E. apply app_inv_tail in E. subst u'. destruct (IH _ Fl Fl' Er) as (A & B). split; [now rewrite A|]. constructor; assumption.
Qed.
Definition texts_of (qu : list (request * bytes)) : list bytes := map snd qu.
Definition begins_at (qu : list (request * bytes)) (i : nat) : nat := len (concat (firstn i (texts_of qu))).

Lemma insts_at_sum us : forall qs i a n y, len qs = len us -> nth_error (qinsts i a qs us) n = Some y -> nth_error us n = Some (qi_text y) /\ qi_at y = a + len (concat (firstn n us)) /\ nth_error qs n = Some (qi_req y).
Proof.
  induction us as [|u us IH]; intros [|q qs] i a n y L N; try discriminate L; [destruct n; discriminate N|]. destruct n as [|n].
  - injection N as <-. cbn. auto.
  - cbn [qinsts nth_error] in N. destruct (IH qs (S i) (a + len u) n y ltac:(now injection L) N) as (A & B & C). cbn [nth_error firstn concat]. rewrite length_app. repeat split; auto. lia.
Qed.
Lemma forall2_nth {A B} (R : A -> B -> Prop) l l' : Forall2 R l l' -> forall i x y, nth_error l i = Some x -> nth_error l' i = Some y -> R x y.
Proof. induction 1 as [|a b l l' H _ IH]; intros [|i] x y N N'; try discriminate N; [injection N as <-; injection N' as <-; exact H|exact (IH i x y N N')]. Qed.
Lemma nth_combine {A B} (l : list A) : forall (l' : list B) i x y, nth_error l i = Some x -> nth_error l' i = Some y -> nth_error (combine l l') i = Some (x, y).
Proof. induction l as [|a l IH]; intros [|b l'] [|i] x y N N'; try discriminate; cbn in *; [now injection N as ->; injection N' as ->|exact (IH l' i x y N N')]. Qed.
Section Reads.
Variables (c : ccfg) (d : scfg) (t : list xev) (b : cconn * sconn).
Hypothesis X : XRun c d t b.
Variable qu : list (request * bytes).
Hypothesis Tx : Forall (fun x => exists cl, ReqOctets strict (snd x) (fst x) cl) qu.
(** The octets that the client wrote or has still to write. *)
Hypothesis Oq : c_out (fst b) ++ c_left (fst b) = concat (texts_of qu).

Theorem reads_requests : len (begun t) = len qu /\ forall i q u, nth_error qu i = Some (q, u) -> exists y, nth_error (begun t) i = Some y /\ qi_text y = u /\ qi_at y = begins_at qu i /\ req_sim q (qi_req y).
Proof.
  destruct b as [k s]. cbn [fst] in Oq. destruct (begun_sent _ _ _ _ _ X) as (us & L & Eb & Ec & F).
  assert (Fs : Forall (fun x : request * bytes => exists cl, ReqOctets strict (snd x) (fst x) cl) (combine (c_sent k) us)).
  { clear - F. induction F as [|q u qs us H F IH]; [constructor|]. cbn. constructor; [exact H|exact IH]. }
  assert (Ss : map snd (combine (c_sent k) us) = us) by (clear - L; revert us L; induction (c_sent k) as [|q l IH]; intros [|u us] L; try discriminate L; [reflexivity|]; cbn; f_equal; apply IH; now injection L).
  destruct (texts_once _ _ Tx Fs) as (A & B); [rewrite Ss, Ec; exact (eq_sym Oq)|]. rewrite Ss in A.
  assert (Lb : len (begun t) = len qu).
  { rewrite Eb. transitivity (len us); [|rewrite <- A; apply length_map]. clear - L. generalize 0 at 1. generalize 0. revert us L. induction (c_sent k) as [|q l IH]; intros [|u us] L a i; try discriminate L; [reflexivity|]. cbn. f_equal. apply IH. now injection L. }
  split; [exact Lb|]. intros i q u N. destruct (nth_error (begun t) i) as [y|] eqn:Ny; [|apply nth_error_None in Ny; assert (i < len qu) by (apply nth_error_Some; congruence); lia].
  exists y. split; [reflexivity|]. rewrite Eb in Ny. destruct (insts_at_sum _ _ _ _ _ _ L Ny) as (Nu & At & Nq). rewrite <- A, nth_error_map, N in Nu. injection Nu as Nu.
  split; [auto|]. split; [rewrite At; unfold begins_at, texts_of; now rewrite A|].
  exact (forall2_nth _ _ _ B i _ _ N (nth_combine _ _ _ _ _ Nq (eq_trans (eq_trans (f_equal (fun l => nth_error l i) (eq_sym A)) ltac:(rewrite nth_error_map, N; reflexivity)) (f_equal Some Nu)))).
Qed.
Lemma asked_method i q u : nth_error qu i = Some (q, u) -> exists q', nth_error (c_sent (fst b)) i = Some q' /\ req_method q' = req_method q.
Proof.
  intros N. destruct (proj2 reads_requests _ _ _ N) as (y & Y & _ & _ & Sm). exists (qi_req y). split; [|symmetry; exact (proj1 Sm)].
  rewrite <- (proj1 (begun_num _ _ _ _ _ (proj2 (run_std c d _ _) X))), nth_error_map, Y. reflexivity.
Qed.

End Reads.

(** ** The responses *)
(** One response: the number of its request, its text, if it is final. *)
Definition row : Type := nat * bytes * bool.
Definition r_no (x : row) : nat := fst (fst x).
Definition r_text (x : row) : bytes := snd (fst x).
Definition r_fin (x : row) : bool := snd x.
Definition r_all (l : list row) : bytes := concat (map r_text l).
Definition off (l : list row) (n : nat) : nat := len (r_all (firstn n l)).
Lemma off_cons x l n : off (x :: l) (S n) = len (r_text x) + off l n.
Proof. unfold off, r_all. cbn. now rewrite length_app. Qed.
Lemma off_next l n x : nth_error l n = Some x -> off l (S n) = off l n + len (r_text x).
Proof.
  revert n. induction l as [|y l IH]; intros [|n] N; try discriminate N.
  - injection N as <-. rewrite off_cons. unfold off. cbn. lia.
  - rewrite !off_cons, (IH n N). lia.
Qed.
(** The front of one row, read off the octets of all. *)
Lemma row_front l : forall n x k, nth_error l n = Some x -> k <= len (r_text x) -> firstn k (r_text x) = firstn k (skipn (off l n) (r_all l)).
Proof.
  induction l as [|y l IH]; intros [|n] x k N L; try discriminate N.
  - injection N as <-. change (off (y :: l) 0) with 0. cbn [skipn]. change (r_all (y :: l)) with (r_text y ++ r_all l). rewrite firstn_app. replace (k - len (r_text y)) with 0 by lia. cbn. now rewrite app_nil_r.
  - rewrite off_cons. change (r_all (y :: l)) with (r_text y ++ r_all l). rewrite skipn_app, skipn_all2 by lia. replace (len (r_text y) + off l n - len (r_text y)) with (off l n) by lia. exact (IH n x k N L).
Qed.
Section Rows.
(** The method of each request. *)
Variable ms : nat -> option bytes.
Definition Ends_itself (x : row) : Prop := exists m r k, ms (r_no x) = Some m /\ RspOctets rstrict m (r_text x) r k /\ r_fin x = negb (interim (rsp_status r)).
Definition Ends_or_closes (x : row) : Prop := exists m r, ms (r_no x) = Some m /\ ((exists k, RspOctets rstrict m (r_text x) r k) \/ ByClose rstrict m (r_text x) r) /\ r_fin x = negb (interim (rsp_status r)).
(** The numbers go up by one behind each final response. *)
Fixpoint Numbers (i : nat) (l : list row) : Prop := match l with [] => True | x :: l => r_no x = i /\ Numbers (if r_fin x then S i else i) l end.
Record Rows (l : list row) : Prop := mkRows { ro_text : Forall Ends_itself l; ro_no : Numbers 0 l }.

Lemma itself_closes x : Ends_itself x -> Ends_or_closes x.
Proof. intros (m & r & k & M & U & E). exists m, r. eauto. Qed.
Lemma text_some x : Ends_or_closes x -> r_text x <> [].
Proof. intros (m & r & _ & [(k & U)|(mi & st & rs & fs & h & _ & E & N & _)] & _); [exact (proj1 (U false))|]. rewrite E. destruct h; [now destruct N|discriminate]. Qed.
Lemma head_once x y T S w z z' : Ends_itself x -> Ends_or_closes y -> r_no x = r_no y -> r_text x ++ T = w ++ z -> r_text y ++ S = w ++ z' -> len (r_text x) <= len w \/ len (r_text y) <= len w -> x = y.
Proof.
  intros (m & r & k & M & U & F) (m' & r' & M' & U' & F') No A B L. rewrite No in M. rewrite M in M'. injection M' as <-.
  assert (Cs : (exists v, r_text y = r_text x ++ v) \/ exists v, r_text x = r_text y ++ v) by (destruct L as [L|L]; [exact (front_cases _ _ _ _ _ _ _ A B L)|destruct (front_cases _ _ _ _ _ _ _ B A L) as [Q|Q]; auto]).
  assert (E : r_text x = r_text y).
  { destruct Cs as [(v & E)|(v & E)]; rewrite E.
    - assert (v = []) as ->; [|symmetry; apply app_nil_r]. destruct U' as [(k' & U')|U'].
      + rewrite E in U'. exact (rsp_not_early _ _ _ _ _ _ _ _ _ U U').
      + rewrite E in U'. pose proof (proj2 (rsp_octets_or_close rstrict m (r_text x ++ v) r v k) (or_introl (ex_intro _ _ (conj eq_refl U)))) as R1.
        pose proof (proj2 (rsp_octets_or_close rstrict m (r_text x ++ v) r' [] CClose) (or_intror (conj U' (conj eq_refl eq_refl)))) as R2. exact (proj1 (rsp_one_cut _ _ _ _ _ _ _ _ _ _ _ R1 R2)).
    - assert (v = []) as ->; [|apply app_nil_r]. rewrite E in U. destruct U' as [(k' & U')|U'].
      + exact (rsp_not_early _ _ _ _ _ _ _ _ _ U' U).
      + exact (proj2 (TRSettled.close_whole _ _ _ _ _ _ _ U' U)). }
  assert (Sm : rsp_status r = rsp_status r').
  { rewrite <- E in U'. destruct U' as [(k' & U')|U'].
    - pose proof (proj2 (U false) []) as R1. pose proof (proj2 (U' false) []) as R2. cbv beta in R1, R2. exact (proj1 (proj2 (proj2 (rsp_one_cut _ _ _ _ _ _ _ _ _ _ _ R1 R2)))).
    - pose proof (proj2 (U true) []) as R1. cbv beta in R1. rewrite app_nil_r in R1.
      pose proof (proj2 (rsp_octets_or_close rstrict m (r_text x) r' [] CClose) (or_intror (conj U' (conj eq_refl eq_refl)))) as R2. exact (proj1 (proj2 (proj2 (rsp_one_cut _ _ _ _ _ _ _ _ _ _ _ R1 R2)))). }
  destruct x as [[i u] f], y as [[j v] g]. cbn in *. rewrite Sm in F. congruence.
Qed.
(** Row [n] of each, as far as [w] goes. *)
Definition Like (w : nat) (l l' : list row) : Prop := forall n x, nth_error l n = Some x -> off l n < w ->
  exists y, nth_error l' n = Some y /\ off l' n = off l n /\ r_no y = r_no x /\ (off l (S n) <= w \/ off l' (S n) <= w -> y = x).
Theorem rows_once : forall l l' i w z z', Forall Ends_itself l -> Forall Ends_or_closes l' -> Numbers i l -> Numbers i l' -> r_all l = w ++ z -> r_all l' = w ++ z' -> Like (len w) l l' /\ Like (len w) l' l.
Proof.
  induction l as [|x l IH]; intros l' i w z z' F F' Nu Nu' A B.
  - cbn in A. symmetry in A. apply app_eq_nil in A as [-> ->]. split; intros n y _ L; cbn in L; lia.
  - destruct w as [|o w0]; [split; intros n y _ L; cbn in L; lia|]. set (w := o :: w0) in *. destruct l' as [|y l']; [discriminate B|].
    inversion F as [|? ? Fx Fl]; subst. inversion F' as [|? ? Fy Fl']; subst. destruct Nu as [Nx Nl]. destruct Nu' as [Ny Nl']. change (r_text x ++ r_all l = w ++ z) in A. change (r_text y ++ r_all l' = w ++ z') in B.
    destruct (Nat.le_gt_cases (len (r_text x)) (len w)) as [L|L]; [|destruct (Nat.le_gt_cases (len (r_text y)) (len w)) as [L'|L']].
    + pose proof (head_once _ _ _ _ _ _ _ Fx Fy (eq_trans Nx (eq_sym Ny)) A B (or_introl L)) as <-.
      assert (Ew : exists w1, w = r_text x ++ w1). { destruct (front_cases w _ _ _ w [] [] A eq_refl L) as [(v & E)|(v & E)]; [exists v; exact E|]. exists []. rewrite E in L |- *. rewrite length_app in L. destruct v; [rewrite !app_nil_r; reflexivity|cbn in L; lia]. }
      destruct Ew as (w1 & Ew). rewrite Ew in A, B. rewrite <- app_assoc in A, B. apply app_inv_head in A, B. destruct (IH l' _ w1 z z' Fl Fl' Nl Nl' A B) as (P & P'). rewrite Ew, length_app.
      assert (G : forall l0 l1, Like (len w1) l0 l1 -> Like (len (r_text x) + len w1) (x :: l0) (x :: l1)).
      { intros l0 l1 P0 [|n] x0 N Lo; [injection N as <-; exists x; auto|]. cbn [nth_error] in N |- *. rewrite off_cons in Lo. destruct (P0 n x0 N ltac:(lia)) as (y0 & N0 & E0 & E1 & E2). exists y0. rewrite !off_cons. repeat split; auto. intros Q. apply E2. lia. }
      split; now apply G.
    + pose proof (head_once _ _ _ _ _ _ _ Fx Fy (eq_trans Nx (eq_sym Ny)) A B (or_intror L')) as <-. lia.
    + assert (G : forall x0 y0 l0 l1, r_no x0 = r_no y0 -> len w < len (r_text x0) -> len w < len (r_text y0) -> Like (len w) (x0 :: l0) (y0 :: l1)).
      { intros x0 y0 l0 l1 E0 L0 L1 [|n] x1 N Lo; [|rewrite off_cons in Lo; lia]. injection N as <-. exists y0. repeat split; auto. rewrite !off_cons. intros Q. lia. }
      split; apply G; congruence || assumption.
Qed.
End Rows.

(** ** A connection of HF *)
Section Conn.
Variables (c : ccfg) (d : scfg) (t : list xev) (b : cconn * sconn).
Hypotheses (X : XRun c d t b) (Si : ServerIdled t) (Hh : H1 t).
Variable qu : list (request * bytes).
Hypothesis Tx : Forall (fun x => exists cl, ReqOctets strict (snd x) (fst x) cl) qu.
Hypothesis Oq : c_out (fst b) ++ c_left (fst b) = concat (texts_of qu).
Local Abbreviation So := (solid_std d).
Local Abbreviation Rs := (proj2 (run_std c d _ _) X).
Definition ms (i : nat) : option bytes := option_map (fun x => req_method (fst x)) (nth_error qu i).
(** What the server of HF has made, as rows: by its own numbers. *)
Definition row_of (x : HFXRun.rinst * bool * bool) : row := (ri_group (fst (fst x)), ri_text (fst (fst x)), snd (fst x)).
Definition rows_ : list row := map row_of (gives_ t).

Lemma req_there i : i < len (begun t) -> exists q u y, nth_error qu i = Some (q, u) /\ nth_error (begun t) i = Some y /\ qi_text y = u /\ qi_at y = begins_at qu i /\ req_sim q (qi_req y).
Proof.
  intros L. destruct (reads_requests _ _ _ _ X _ Tx Oq) as (E & A). rewrite E in L. destruct (nth_error qu i) as [[q u]|] eqn:N; [|apply nth_error_None in N; lia]. destruct (A _ _ _ N) as (y & Y & B). exists q, u, y. auto.
Qed.
Lemma rows_text : r_all rows_ = outs ToClient t ++ to_go ToClient b.
Proof.
  destruct (mades_tile ToClient _ _ _ _ X) as (_ & E). rewrite <- E. unfold r_all, rows_, texts, mades, gives_. f_equal. clear. induction t as [|e l IH]; [reflexivity|]. cbn [flat_map]. rewrite !map_app, IH. f_equal.
  assert (G : forall gs sw, map r_text (map row_of (marks sw gs)) = map mi_text (map IRsp gs)) by (intros gs sw; rewrite <- (marks_in sw gs) at 2; rewrite !map_map; reflexivity). destruct e; try reflexivity; apply G.
Qed.
Lemma tiles_off G : forall a n x, Tiles a (map IRsp (map (fun x => fst (fst x)) G)) -> nth_error G n = Some x -> ri_at (fst (fst x)) = a + off (map row_of G) n /\ stop (fst (fst x)) = a + off (map row_of G) (S n).
Proof.
  induction G as [|y G IH]; intros a [|n] x T N; try discriminate N; destruct T as [T1 T2].
  - injection N as <-. cbn [map]. rewrite off_cons. cbn [mi_at] in T1. unfold stop, off. cbn. unfold row_of, r_text. cbn. lia.
  - cbn [map]. rewrite !off_cons. destruct (IH _ _ _ T2 N) as (A & B). unfold mi_end in A, B. cbn [mi_at mi_text] in A, B, T1. unfold r_text, row_of in *. cbn [fst snd] in *. split; lia.
Qed.
Lemma rows_at n g l s : nth_error (gives_ t) n = Some (g, l, s) -> nth_error rows_ n = Some (row_of (g, l, s)) /\ ri_at g = off rows_ n /\ stop g = off rows_ (S n).
Proof.
  intros N. split; [unfold rows_; now rewrite nth_error_map, N|]. destruct (gens_lie _ _ _ So _ _ Rs) as [T _]. rewrite <- gives_gens in T. exact (tiles_off _ 0 _ _ T N).
Qed.
Lemma row_back n x : nth_error rows_ n = Some x -> exists g l s, nth_error (gives_ t) n = Some (g, l, s) /\ x = (ri_group g, ri_text g, l).
Proof. unfold rows_. rewrite nth_error_map. destruct (nth_error (gives_ t) n) as [[[g l] s]|]; [|discriminate]. intros [= <-]. eauto. Qed.
Lemma rows_number : Numbers 0 rows_.
Proof.
  pose proof (server_counts _ _ _ _ _ Rs) as C. unfold rows_. revert C. generalize (said_ (snd b)). generalize 0. induction (gives_ t) as [|[[g l] s] G IH]; intros n m C; [exact I|]. destruct C as (E & C). split; [exact E|]. exact (IH _ _ C).
Qed.
Lemma give_asked g l s : In (g, l, s) (gives_ t) -> exists q u y, nth_error qu (ri_group g) = Some (q, u) /\ nth_error (begun t) (ri_group g) = Some y /\ req_sim q (qi_req y).
Proof.
  intros I. destruct (ask_there _ _ _ _ _ X Si (gives_in _ _ _ _ I)) as (y & _ & _ & Y & _). destruct (req_there (ri_group g)) as (q & u & y' & N & Y' & _ & _ & Sm); [apply nth_error_Some; congruence|]. rewrite Y in Y'. injection Y' as <-. eauto 6.
Qed.
Lemma rows_close : Forall (Ends_or_closes ms) rows_.
Proof.
  apply Forall_forall. intros x I. unfold rows_ in I. apply in_map_iff in I as ([[g l] s] & <- & I). destruct (give_asked _ _ _ I) as (q & u & y & N & Y & Sm).
  exists (req_method q), (ri_rsp g). split; [unfold ms, r_no, row_of; cbn; now rewrite N|]. split.
  - assert (Q : nth_error (c_sent (fst b)) (ri_group g) = Some (qi_req y)) by (rewrite <- (proj1 (begun_num _ _ _ _ _ Rs)), nth_error_map, Y; reflexivity).
    rewrite (proj1 Sm). destruct b as [k s0]. exact (asked_text _ _ _ _ _ _ _ X (h1_framings _ _ _ _ _ X Hh) (gives_in _ _ _ _ I) Q).
  - unfold r_fin, row_of. cbn. destruct l; [now rewrite (last_final _ _ _ _ _ _ _ Rs I)|now rewrite (front_true _ _ _ _ _ _ _ Rs I)].
Qed.

(** One that some reader has to its end, for the same method, ends by itself. *)
Lemma whole_framed g l s m r k : In (g, l, s) (gives_ t) -> ms (ri_group g) = Some m -> RspOctets rstrict m (ri_text g) r k -> Framed g.
Proof.
  intros I M U. pose proof rows_close as Fa. rewrite Forall_forall in Fa. unfold Framed.
  destruct (give_asked _ _ _ I) as (q & u & y & N & Y & Sm). assert (Q : nth_error (c_sent (fst b)) (ri_group g) = Some (qi_req y)) by (rewrite <- (proj1 (begun_num _ _ _ _ _ Rs)), nth_error_map, Y; reflexivity).
  assert (Em : m = req_method q) by (unfold ms in M; rewrite N in M; cbn in M; congruence). rewrite (proj1 Sm) in Em. subst m.
  destruct b as [k0 s0]. destruct (asked_text _ _ _ _ _ _ _ X (h1_framings _ _ _ _ _ X Hh) (gives_in _ _ _ _ I) Q) as [(h & U')|C]; [exists (req_method (qi_req y)), h; exact U'|exfalso].
  exact (TRStandard.not_close _ _ _ _ _ _ _ _ [] [] U C eq_refl (rprofile_le_lenient _) (fun x r0 => HFDuplex.byclose_mono (req_method (qi_req y)) x r0)).
Qed.

(** *** What the server has taken *)
Lemma begin_row i y : nth_error (begun t) i = Some y -> exists q u, nth_error qu i = Some (q, u) /\ qi_at y = begins_at qu i /\ qi_text y = u /\ qi_at y + len (qi_text y) = begins_at qu (S i) /\ req_sim q (qi_req y).
Proof.
  intros Y. destruct (req_there i) as (q & u & y' & N & Y' & Et & Ea & Sm); [apply nth_error_Some; congruence|]. rewrite Y in Y'. injection Y' as <-. exists q, u. split; [exact N|]. split; [exact Ea|]. split; [exact Et|]. split; [|exact Sm].
  rewrite Ea, Et. unfold begins_at, texts_of. assert (E : firstn (S i) (map snd qu) = firstn i (map snd qu) ++ [u]).
  { rewrite !firstn_map. clear - N. revert i N. induction qu as [|[q0 u0] l0 IH]; intros [|i] N; try discriminate N; [now injection N as _ ->|]. cbn in *. f_equal. exact (IH i N). }
  rewrite E, concat_app, length_app. cbn. rewrite app_nil_r. reflexivity.
Qed.
(** Each thing that the server took, by its own reading, lies in one request
    from its beginning, and is all of it if it was taken for whole. *)
Theorem reads_cut a k f : In (a, k, f) (bk_got (book_of t)) -> exists i q u, nth_error qu i = Some (q, u) /\ a = begins_at qu i /\ k <= len u /\ (f = true -> k = len u).
Proof.
  intros I. destruct (run_boundary _ _ _ _ X _ _ _ I) as (y & Iy & <- & L & E). apply In_nth_error in Iy as (i & Y). destruct (begin_row _ _ Y) as (q & u & N & Ea & <- & _). exists i, q, (qi_text y). auto.
Qed.
(** Also what it holds to be one before it has the octets. *)
Theorem reads_bound a k : TRPledge.Bound_in (std d) c d t a k -> exists i q u, nth_error qu i = Some (q, u) /\ a = begins_at qu i /\ k = len u.
Proof.
  intros (t1 & t2 & E0 & P). destruct (TRPledge.pl_can _ _ _ _ _ _ P) as (t' & b' & R' & I). pose proof Rs as R. rewrite E0 in R.
  pose proof (run_boundary _ _ _ _ (proj1 (run_std c d _ _) R')) as Bd. destruct (Bd _ _ _ I) as (y & Y & A & _ & E). specialize (E eq_refl).
  pose proof (got_some _ _ _ So _ _ _ _ R' I) as Pn. destruct (whole_front _ _ _ _ _ _ R) as (b1 & R1). pose proof (sound _ _ _ (so_head _ So) _ _ R1) as S. destruct (TRPledge.pl_in _ _ _ _ _ _ P) as [At Ps]. destruct (sd_at _ _ S At) as (l0 & El).
  assert (J : In (a, 0, false) (bk_got (book_of t1))) by (rewrite El, Ps; apply in_elt). pose proof (sd_got _ _ S _ _ _ J) as Q. unfold in_reach in Q. cbn [fst snd] in Q.
  apply In_nth_error in Y as (j & Y). destruct (early_req _ _ _ (so_head _ So) t1 t' b' a j R' ltac:(lia) ltac:(exists y; split; [exact Y|lia])) as (y2 & Y2 & _).
  assert (y2 = y) as -> by (rewrite begun_app, nth_error_app1 in Y by (apply nth_error_Some; congruence); congruence).
  assert (Yt : nth_error (begun t) j = Some y) by (rewrite E0, begun_app, nth_error_app1 by (apply nth_error_Some; congruence); exact Y2). destruct (begin_row _ _ Yt) as (q & u & N & Ea & <- & _). exists j, q, (qi_text y). subst a. auto.
Qed.

(** The number: entry [i] of the server's log is a request taken whole, so it
    is request [i] of the client. *)
Theorem reads_numbered i q a z k0 dd : In (XsTake i (Took q) a z k0 dd) t -> exists q' u, nth_error qu i = Some (q', u) /\ a = begins_at qu i /\ z = begins_at qu (S i) /\ req_sim q' q.
Proof.
  intros I. apply in_split in I as (t1 & t2 & E0). pose proof X as X0. rewrite E0 in X0. change (XsTake i (Took q) a z k0 dd :: t2) with ([XsTake i (Took q) a z k0 dd] ++ t2) in X0. rewrite app_assoc in X0. destruct (xrun_split _ _ _ _ _ X0) as (b2 & X2 & _).
  assert (Ql : forall t' b', XRun c d t' b' -> t' = t1 ++ [XsTake i (Took q) a z k0 dd] -> exists b1, XRun c d t1 b1 /\ XStep c d b1 (XsTake i (Took q) a z k0 dd) b').
  { intros t' b' X' E'. destruct X' as [|t0 b0 e0 b0' X' S0]; [destruct t1; discriminate E'|]. apply app_inj_tail in E' as [-> ->]. eauto. }
  destruct (Ql _ _ X2 eq_refl) as (b1 & X1 & S1). pose proof (xrun_state _ _ _ _ X1) as Eb. subst b1. destruct (xstep_parts _ _ _ _ _ S1) as (_ & _ & Fa). pose proof (proj1 S1) as O. unfold Occurs in O. pose proof (boundary_here _ _ _ X1) as Bh. pose proof (proj2 (run_texts _ _ _ _ X1)) as St.
  destruct (replay t1) as [k s] eqn:Rt. destruct (srun_suffix _ _ (proj1 (proj2 (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X1))))) as (v & Ev). cbn [fst snd xfacts server_ev SOccurs] in *. destruct O as ((_ & Rd & _) & _). destruct Fa as (-> & -> & Lz).
  assert (Op : Opening (s_mode s)) by (inversion Rd; subst; [now left|right; eexists; reflexivity]). destruct (Bh Op) as (bb & E & A). clear Bh.
  assert (Rq : exists c0, Req lenient_req (s_in s) q (skipn (z - spos s) (s_in s)) c0) by (inversion Rd; subst; eauto). destruct Rq as (c0 & Rq).
  destruct (skipn (len (s_log s)) (begun t1)) as [|y rest] eqn:K.
  - cbn in E. apply app_eq_nil in E as [E _]. rewrite E in Rq. destruct (req_empty _ _ _ _ Rq).
  - pose proof (skipn_cons_nth _ _ _ _ K) as N. pose proof (A _ N) as Ay. destruct (St y (nth_error_In _ _ N)) as (cl0 & _ & R0). pose proof (R0 (concat (map qi_text rest))) as R1. cbn [map concat] in E. rewrite <- E in R1.
    destruct (req_one_cut _ _ _ _ _ _ _ _ _ R1 (req_more _ _ _ _ _ bb Rq)) as (Ec & Sm).
    assert (Yt : nth_error (begun t) (len (s_log s)) = Some y) by (rewrite E0, begun_app, nth_error_app1 by (apply nth_error_Some; congruence); exact N).
    destruct (begin_row _ _ Yt) as (q' & u & Nq & Ea & _ & Ez & Sq). exists q', u. split; [exact Nq|]. split; [congruence|]. split; [|exact (req_sim_trans _ _ _ Sq Sm)].
    rewrite <- Ez, Ay. apply (f_equal (@List.length _)) in E, Ec, Ev. repeat rewrite length_app in E. repeat rewrite length_app in Ec. rewrite length_app in Ev. rewrite length_skipn in Ec. unfold spos in *. lia.
Qed.

(** *** Against rows that are given *)
Variables (l : list row) (w z : bytes).
Hypotheses (Ro : Rows ms l) (Ew : r_all l = w ++ z) (Ow : outs ToClient t = w).
Theorem reads_rows : Like (len w) l rows_ /\ Like (len w) rows_ l.
Proof. pose proof rows_text as E. rewrite Ow in E. destruct Ro as [F N]. exact (rows_once ms l rows_ 0 w z _ F rows_close N rows_number Ew E). Qed.
Lemma wrote_len : wrote_ t = len w. Proof. unfold wrote_. now rewrite Ow. Qed.
(** One of the connection, and its row. *)
Theorem give_row g f s : In (g, f, s) (gives_ t) -> ri_at g < len w -> exists n x, nth_error l n = Some x /\ r_no x = ri_group g /\ off l n = ri_at g /\ (stop g <= len w \/ off l (S n) <= len w -> r_text x = ri_text g /\ r_fin x = f /\ stop g = off l (S n)).
Proof.
  intros I L. apply In_nth_error in I as (n & N). destruct (rows_at _ _ _ _ N) as (N' & A & B). destruct (proj2 reads_rows _ _ N' ltac:(lia)) as (x & Nx & Ex & No & Q). exists n, x. split; [exact Nx|]. split; [exact No|]. split; [lia|].
  intros Hl. rewrite B in Hl |- *. specialize (Q Hl). split; [now rewrite Q|]. split; [now rewrite Q|]. rewrite (off_next _ _ _ Nx), (off_next _ _ _ N'), Ex, Q. reflexivity.
Qed.
Theorem row_give n x : nth_error l n = Some x -> off l n < len w -> exists g f s, In (g, f, s) (gives_ t) /\ r_no x = ri_group g /\ off l n = ri_at g /\ (stop g <= len w \/ off l (S n) <= len w -> r_text x = ri_text g /\ r_fin x = f /\ stop g = off l (S n)).
Proof.
  intros Nx L. destruct (proj1 reads_rows _ _ Nx L) as (y & N' & Ex & No & Q). destruct (row_back _ _ N') as (g & f & s & N & ->). destruct (rows_at _ _ _ _ N) as (_ & A & B). exists g, f, s. split; [exact (nth_error_In _ _ N)|]. split; [symmetry; exact No|]. split; [lia|].
  intros Hl. rewrite B in Hl |- *. assert (Q' : (ri_group g, ri_text g, f) = x) by (apply Q; tauto). rewrite <- Q'. split; [reflexivity|]. split; [reflexivity|]. rewrite (off_next _ _ _ Nx), (off_next _ _ _ N'), Ex, <- Q'. reflexivity.
Qed.

(** What is written of it, if it goes on, are octets of the row. *)
Theorem front_row g f s : In (g, f, s) (gives_ t) -> ri_at g < len w < stop g -> exists n x y, nth_error l n = Some x /\ r_no x = ri_group g /\ off l n = ri_at g /\ y <> [] /\ r_text x = firstn (len w - ri_at g) (ri_text g) ++ y.
Proof.
  intros I (L1 & L2). destruct (give_row _ _ _ I L1) as (n & x & Nx & No & Of & Q). exists n, x, (skipn (len w - ri_at g) (r_text x)). split; [exact Nx|]. split; [exact No|]. split; [exact Of|].
  assert (Lx : len w < off l (S n)) by (destruct (Nat.le_gt_cases (off l (S n)) (len w)) as [Y|Y]; [destruct (Q (or_intror Y)) as (_ & _ & Es); lia|exact Y]). rewrite (off_next _ _ _ Nx) in Lx. split.
  - intros Z0. apply (f_equal (@List.length _)) in Z0. rewrite length_skipn in Z0. cbn in Z0. lia.
  - rewrite <- (firstn_skipn (len w - ri_at g) (r_text x)) at 1. f_equal. apply In_nth_error in I as (j & Nj). destruct (rows_at _ _ _ _ Nj) as (Nr & A & _). change (ri_text g) with (r_text (row_of (g, f, s))).
    rewrite (row_front _ _ _ _ Nx) by lia. rewrite (row_front _ _ _ _ Nr) by (unfold r_text, row_of; cbn; unfold stop in L2; lia). rewrite Of, <- A, Ew, rows_text, Ow, !skipn_app, !firstn_app, !length_skipn. replace (len w - ri_at g - (len w - ri_at g)) with 0 by lia. reflexivity.
Qed.

(** *** For which request each octet was made, by the server's own book *)
Theorem reads_source n x p : nth_error l n = Some x -> off l n <= p < off l (S n) -> p < len w ->
  exists g f s y k, In (g, f, s) (gives_ t) /\ ri_at g <= p < stop g /\ ri_group g = r_no x /\ nth_error (begun t) (r_no x) = Some y /\ nth_error (bk_back (book_of t)) p = Some (Some (qi_at y, k)).
Proof.
  intros Nx Lp Lw. destruct (row_give _ _ Nx ltac:(lia)) as (g & f & s & I & No & A & B).
  assert (Ls : p < stop g) by (destruct (Nat.le_gt_cases (stop g) (len w)) as [Q|Q]; [destruct (B (or_introl Q)) as (_ & _ & E); lia|lia]).
  destruct (ask_there _ _ _ _ _ X Si (gives_in _ _ _ _ I)) as (y & a & k & Y & Bk & Ea). exists g, f, s, y, k. split; [exact I|]. split; [lia|]. split; [auto|]. rewrite No. split; [exact Y|].
  rewrite (one_label _ _ _ So _ _ _ _ Rs (gives_in _ _ _ _ I) (conj (ltac:(lia) : ri_at g <= p) Ls)). congruence.
Qed.

(** *** What the client has read *)
Variable m : nat.
Hypotheses (Lm : m <= len l) (Lw : off l m <= len w) (Kp : kpos (fst b) = off l m).
Lemma row_in F : forall a k, Row a F k -> (forall i a' z' f s, In (i, a', z', f, s) F -> a <= a' < z' /\ z' <= k) /\ forall p, a <= p < k -> exists i a' z' f s, In (i, a', z', f, s) F /\ a' <= p < z'.
Proof.
  induction F as [|[[[[i0 a0] z0] f0] s0] F IH]; intros a k R; [cbn in R; subst; split; [intros ? ? ? ? ? []|intros; lia]|]. destruct R as (-> & L & R). destruct (IH _ _ R) as (A & B). pose proof (row_le _ _ _ R) as Le. split.
  - intros i a' z' f s [[= <- <- <- <- <-]|I]; [lia|]. destruct (A _ _ _ _ _ I). lia.
  - intros p Lp. destruct (Nat.lt_ge_cases p z0) as [Q|Q]; [exists i0, a, z0, f0, s0; split; [now left|lia]|]. destruct (B p ltac:(lia)) as (i & a' & z' & f & s & I & Lq). exists i, a', z', f, s. split; [now right|exact Lq].
Qed.
Lemma off_up n n' : n <= n' -> off l n <= off l n'.
Proof. intros L. unfold off, r_all. rewrite <- (firstn_skipn n (firstn n' l)), firstn_firstn, Nat.min_l, map_app, concat_app, length_app by exact L. lia. Qed.
Lemma off_grows n n' : n < n' -> n < len l -> off l n < off l n'.
Proof.
  intros Lt Ln. destruct (nth_error l n) as [x|] eqn:N; [|apply nth_error_None in N; lia]. pose proof (off_up (S n) n' Lt). pose proof (off_next _ _ _ N) as E. destruct Ro as [F _]. rewrite Forall_forall in F. pose proof (text_some _ _ (itself_closes _ _ (F _ (nth_error_In _ _ N)))) as Ne. assert (0 < len (r_text x)) by (destruct (r_text x); [now destruct Ne|cbn; lia]). lia.
Qed.
Theorem reads_files :
  (forall i a z' f s, In (i, a, z', f, s) (files_ t) -> exists n x, n < m /\ nth_error l n = Some x /\ i = r_no x /\ a = off l n /\ z' = off l (S n) /\ f = r_fin x) /\
  (forall n x, n < m -> nth_error l n = Some x -> exists s, In (r_no x, off l n, off l (S n), r_fin x, s) (files_ t)).
Proof.
  destruct (h1_s2_ends _ _ _ _ X Hh Si) as (St & En). pose proof (proj2 (client_counts _ _ _ _ _ Rs) St) as R. rewrite Kp in R. destruct (row_in _ _ _ R) as (A & B).
  assert (G : forall i a z' f s, In (i, a, z', f, s) (files_ t) -> exists n x, n < m /\ nth_error l n = Some x /\ i = r_no x /\ a = off l n /\ z' = off l (S n) /\ f = r_fin x).
  { intros i a z' f s I. destruct (A _ _ _ _ _ I) as (La & Lz). destruct (gen_at _ _ _ So _ _ a Rs) as (g & f' & s' & Ig & Lg).
    { pose proof wrote_len. destruct (gens_lie _ _ _ So _ _ Rs) as [_ E]. rewrite <- E. destruct (mades_lie _ _ _ ToClient _ _ Rs) as [_ Tx0]. assert (E1 : mades ToClient t = map IRsp (gens t)) by (unfold mades, gens; clear; induction t as [|e t0 IH]; [reflexivity|]; cbn [flat_map]; now rewrite IH, map_app). rewrite <- E1, Tx0, length_app. unfold wrote_ in *. lia. }
    assert (M : Nat.max (ri_at g) a < Nat.min (stop g) z') by lia. destruct (En _ _ _ _ _ _ _ _ Ig I M) as (Ea & <- & Fr & Mn). destruct (give_row _ _ _ Ig ltac:(lia)) as (n & x & Nx & No & Of & Q). exists n, x.
    assert (Ln : n < m). { destruct (Nat.lt_ge_cases n m) as [Y|Y]; [exact Y|]. pose proof (off_up _ _ Y). lia. }
    split; [exact Ln|]. split; [exact Nx|]. split; [rewrite No; symmetry; rewrite <- Ea in I; exact (ask_owner _ _ _ _ _ _ _ _ _ _ _ _ So Rs St En Ig I)|]. split; [lia|]. pose proof (off_up _ _ Ln) as Lu. assert (Lv : off l (S n) <= len w) by lia. destruct (Q (or_intror Lv)) as (Et & Ef & Es).
    split; [|auto]. pose proof (sh_end (fun _ _ => False) (fun _ => False) _ (run_shape _ _ _ _ _ So Rs) _ _ _ _ _ _ _ _ En Ig I M). pose proof wrote_len. lia. }
  split; [exact G|]. intros n x Ln Nx. destruct (B (off l n)) as (i & a' & z' & f & s & I & L); [pose proof (off_grows _ _ Ln ltac:(lia)); lia|]. destruct (G _ _ _ _ _ I) as (n' & x' & Ln' & Nx' & -> & -> & -> & ->).
  assert (n' = n) as ->. { destruct (Nat.lt_trichotomy n n') as [Y|[Y|Y]]; [pose proof (off_grows _ _ Y ltac:(lia)); lia|auto|pose proof (off_up _ _ Y); lia]. } rewrite Nx in Nx'. injection Nx' as <-. eauto.
Qed.
End Conn.
