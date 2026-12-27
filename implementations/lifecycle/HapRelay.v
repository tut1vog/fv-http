(** * IV563 to IV578: which request a relayed response answers

    [HapOrigin.xst] follows the requests from the client connection to one
    server connection.  Of the responses it knows two bits ([HapBack.rsp]),
    which say whether the server connection may be used again; they name no
    response, and are no evidence for whose it is.

    Here the state has in addition what the code of HAProxy 3.5.0 keeps,
    written by reading it (IV-O393, IV-O394, IV-O395):

    - a stream has an identity, [sid], for its address.  It is not a request
      number.  [y_own] and [y_att] are records of the past: which stream was
      made for each request, and which was attached at each attachment;
    - [y_fcur]: the stream whose front end is [h1c->h1s] of the client
      connection; [y_bcur]: the one whose back end is [h1c->h1s] of the
      server connection.  Each connection has room for one;
    - [y_ch]: the response channel [strm->res], one for each stream;
    - [y_res]: [h1s->res.state] is H1_MSG_DONE on the server side, reset by
      [h1s_new]; [y_fsent]: the same on the client side;
    - [y_in], [y_pos]: the octets that arrived from the server, and how many
      of them [h1_process_demux] consumed.

    The steps for responses:
    - [YResp] ([h1_rcv_buf], [h1_process_demux]): the stream attached to the
      server connection takes one final response from the front of the
      unread octets, as [FvHttp.HapResp.hap_resp] reads it, into its own
      channel;
    - [YPut] ([h1_snd_buf], [h1_process_mux]): the stream at the client
      connection writes what its own channel holds.
    Both are events of completion.  No step mentions a request number, the
    number of a response, or that the two streams are the same.

    [rules]: three conditions of the code that can be switched off, to see
    what rests on them (IV589):
    - [r_done]: a server connection is kept only if the response was read to
      its end ([h1s_destroy], [res.state]);
    - [r_rest]: and only if nothing unread is left ([h1s_finish_detach]),
      and unread octets on an idle connection close it ([h1_process]);
    - [r_next]: a client connection goes on to its next request only when
      the response was written to its end ([h1s_destroy]).

    Results, for every run:
    - [read_stream] (IV573): a response that was read has one stream, the
      one attached at the time;
    - [relay_forwarded] (IV577), the main result: if the response written
      for request [i] is one that the stream of attachment [k] read, then
      the forwarding record has [((0, i), k)].  It uses none of the three
      rules;
    - [reads_in_order] (IV573): with [r_done], response number [m] on the
      server connection was read by attachment number [m];
    - [writes_in_order] (IV578): with [r_next], response number [i] on the
      client connection was written for request number [i];
    - [relay_up], [relay_once] (IV578): relayed responses keep their order,
      and none is relayed twice.

    Not claimed: that a response was made for the request it is relayed to.
    That needs the server ([HapRespSrc]).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec.
From FvHttp Require HapResp.
From FvHapBridge Require Import HapHtx HapEmit HapBack.
From IVLife Require Import HapBackConn HapSafe HapOrigin HapFwdRec.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** A final response as HAProxy holds it. *)
Record resp := Resp { rp_vsn : bytes; rp_code : nat; rp_fields : list field; rp_body : bytes; rp_trail : list field; rp_close : bool }.

(** The method that the stream wrote to the server ([h1s->meth]). *)
Definition meth_of (h : htx) : bytes := match hx_blks h with BSl m _ _ _ :: _ => m | _ => [] end.

(** One final response [r] at the front of [t ++ rest], and [t] is what it
    takes.  Interim responses in front of it, and responses that end with
    the connection, are outside (IV-O396). *)
Definition Reads1 (q11 : bool) (m t rest : bytes) (r : resp) : Prop :=
  HapResp.hap_resp false q11 m (t ++ rest) = HapResp.HRAccept (rp_vsn r) (rp_code r) (rp_fields r) (rp_body r) (rp_trail r) rest (rp_close r) /\
  (exists v why x, HapResp.prun HapResp.PBefore (t ++ rest) = HapResp.PDone v (rp_code r) why x) /\ 200 <= rp_code r.

Record rules := Rules { r_done : bool; r_rest : bool; r_next : bool }.
Definition code : rules := Rules true true true.

(** A response that was read: its stream, its place, its value. *)
Record rd := Rd { rd_sid : nat; rd_at : nat * nat; rd_val : resp }.
(** A response that was written to the client: its stream, its place, and
    the number of the response on the server connection that it is, with the
    value; [None]: HAProxy's own, or not from this connection. *)
Record wr := Wr { wr_sid : nat; wr_at : nat * nat; wr_from : option (nat * resp) }.

Record yst := Yst {
  (* the requests, with their own records of the past *)
  y_x : xst;
  (* what the program holds *)
  y_strm : option nat;                   (* the stream of [x_str] *)
  y_fcur : option nat; y_fsent : bool; y_fend : bool;
  y_bcur : option nat; y_res : bool;
  y_in : bytes; y_pos : nat;
  y_ch : nat -> option (nat * resp);     (* the number is a record of the past *)
  (* records of the past: no step depends on them, but [y_own] keeps names
     fresh, and lengths number and place the next entry *)
  y_out : nat;                           (* octets written to the client *)
  y_own : list nat; y_att : list nat; y_rd : list rd; y_wr : list wr }.
Definition ys0 : yst := Yst xs0 None None false false None false [] 0 (fun _ => None) 0 [] [] [] [].
Definition upd {T : Type} (f : nat -> T) (k : nat) (v : T) : nat -> T := fun j => if j =? k then v else f j.

(** What the end of a stream takes from its response ([HapBack.rsp]): here
    it is read off the state. *)
Definition Link (u : rules) (s : yst) (v : bev) : Prop :=
  match v with EDetach r => (r_done u = true -> rs_done r = true -> y_res s = true) /\ (r_rest u = true -> rs_kal r = true -> length (y_in s) = y_pos s) | _ => True end.
Definition bcur_after (s : yst) (v : bev) : option nat := match v with EDetach _ => None | _ => y_bcur s end.

Section RUN.
Variables (u : rules) (K : Type) (e : exec K).

Inductive ystep : yst -> yst -> Prop :=
(* the requests, with the rules of [HapOrigin.xstep] *)
| YRead s x' sid : xstep K e (y_x s) x' -> x_got x' = S (x_got (y_x s)) -> y_fcur s = None -> y_fend s = false -> ~ In sid (y_own s) ->
    ystep s (Yst x' (Some sid) (Some sid) false false (y_bcur s) (y_res s) (y_in s) (y_pos s) (y_ch s) (y_out s) (y_own s ++ [sid]) (y_att s) (y_rd s) (y_wr s))
| YTake s n h p b' sid : x_str (y_x s) = Some (n, h) -> bstep (x_back (y_x s)) (EAttach p h) b' -> y_strm s = Some sid -> (r_rest u = true -> length (y_in s) = y_pos s) ->
    ystep s (Yst (Xst (x_got (y_x s)) None (x_who (y_x s) ++ [n]) (x_gone (y_x s)) b') None (y_fcur s) (y_fsent s) (y_fend s) (Some sid) false (y_in s) (y_pos s) (y_ch s) (y_out s) (y_own s) (y_att s ++ [sid]) (y_rd s) (y_wr s))
| YAway s n h : x_str (y_x s) = Some (n, h) ->
    ystep s (Yst (Xst (x_got (y_x s)) None (x_who (y_x s)) (x_gone (y_x s) ++ [n]) (x_back (y_x s))) None (y_fcur s) (y_fsent s) (y_fend s) (y_bcur s) (y_res s) (y_in s) (y_pos s) (y_ch s) (y_out s) (y_own s) (y_att s) (y_rd s) (y_wr s))
| YBack s v b' : bstep (x_back (y_x s)) v b' -> ~ attaches v -> Link u s v ->
    ystep s (Yst (Xst (x_got (y_x s)) (x_str (y_x s)) (x_who (y_x s)) (x_gone (y_x s)) b') (y_strm s) (y_fcur s) (y_fsent s) (y_fend s) (bcur_after s v) (y_res s) (y_in s) (y_pos s) (y_ch s) (y_out s) (y_own s) (y_att s) (y_rd s) (y_wr s))
(* the server connection, towards HAProxy *)
| YRecv s z : ystep s (Yst (y_x s) (y_strm s) (y_fcur s) (y_fsent s) (y_fend s) (y_bcur s) (y_res s) (y_in s ++ z) (y_pos s) (y_ch s) (y_out s) (y_own s) (y_att s) (y_rd s) (y_wr s))
| YResp s sid st q11 t rest r : y_bcur s = Some sid -> b_cur (x_back (y_x s)) = Some st -> s_put st <> [] -> y_res s = false ->
    skipn (y_pos s) (y_in s) = t ++ rest -> t <> [] -> Reads1 q11 (meth_of (s_h st)) t rest r ->
    ystep s (Yst (y_x s) (y_strm s) (y_fcur s) (y_fsent s) (y_fend s) (y_bcur s) true (y_in s) (y_pos s + length t)
      (upd (y_ch s) sid (Some (length (y_rd s), r))) (y_out s) (y_own s) (y_att s) (y_rd s ++ [Rd sid (y_pos s, y_pos s + length t) r]) (y_wr s))
(* the client connection, towards the client *)
| YPut s sid m r o : y_fcur s = Some sid -> y_fsent s = false -> y_ch s sid = Some (m, r) -> 0 < o ->
    ystep s (Yst (y_x s) (y_strm s) (y_fcur s) true (y_fend s) (y_bcur s) (y_res s) (y_in s) (y_pos s) (upd (y_ch s) sid None) (y_out s + o) (y_own s) (y_att s) (y_rd s) (y_wr s ++ [Wr sid (y_out s, y_out s + o) (Some (m, r))]))
| YOwn s sid o : y_fcur s = Some sid -> y_fsent s = false -> y_ch s sid = None -> 0 < o ->
    ystep s (Yst (y_x s) (y_strm s) (y_fcur s) true (y_fend s) (y_bcur s) (y_res s) (y_in s) (y_pos s) (y_ch s) (y_out s + o) (y_own s) (y_att s) (y_rd s) (y_wr s ++ [Wr sid (y_out s, y_out s + o) None]))
| YNext s sid : y_fcur s = Some sid -> (r_next u = true -> y_fsent s = true) ->
    ystep s (Yst (y_x s) (y_strm s) None (y_fsent s) (y_fend s) (y_bcur s) (y_res s) (y_in s) (y_pos s) (y_ch s) (y_out s) (y_own s) (y_att s) (y_rd s) (y_wr s))
| YEnd s : ystep s (Yst (y_x s) (y_strm s) None (y_fsent s) true (y_bcur s) (y_res s) (y_in s) (y_pos s) (y_ch s) (y_out s) (y_own s) (y_att s) (y_rd s) (y_wr s)).
Inductive yrun : yst -> Prop :=
| YR0 : yrun ys0
| YRS s s' : yrun s -> ystep s s' -> yrun s'.

(** ** The requests are those of [HapOrigin] (IV561) *)
Theorem run_x s : yrun s -> xrun K e (y_x s).
Proof.
  induction 1 as [|s s' _ IH S]; [constructor|]. destruct S; cbn [y_x]; try exact IH.
  - exact (XRS _ _ _ _ IH H).
  - exact (XRS _ _ _ _ IH (XTake K e (y_x s) n h p b' H H0)).
  - exact (XRS _ _ _ _ IH (XAway K e (y_x s) n h H)).
  - exact (XRS _ _ _ _ IH (XBack K e (y_x s) v b' H H0)).
Qed.

(** ** Streams and numbers *)
Lemma read_step x x' : xstep K e x x' -> x_got x' = S (x_got x) -> x_who x' = x_who x /\ x_back x' = x_back x /\ forall n h, x_str x' = Some (n, h) -> n = x_got x.
Proof.
  intros S G. destruct S; cbn [x_got x_who x_back x_str] in *; try lia; (split; [reflexivity|split; [reflexivity|]]).
  - intros n h' E. injection E as <- _. reflexivity.
  - intros n h E. discriminate E.
Qed.

Record Names (s : yst) : Prop := mkNames {
  na_once : NoDup (y_own s);
  na_len : length (y_own s) = x_got (y_x s);
  na_strm : forall n h, x_str (y_x s) = Some (n, h) -> exists sid, y_strm s = Some sid /\ nth_error (y_own s) n = Some sid;
  na_att : Forall2 (fun sid n => nth_error (y_own s) n = Some sid) (y_att s) (x_who (y_x s));
  na_front : forall sid, y_fcur s = Some sid -> exists l, y_own s = l ++ [sid];
  na_back : forall sid, y_bcur s = Some sid -> exists l, y_att s = l ++ [sid] }.
Lemma nth_more {T : Type} (l : list T) x n y : nth_error l n = Some y -> nth_error (l ++ [x]) n = Some y.
Proof. intros E. rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence. Qed.
Lemma nth_last {T : Type} (l : list T) x : nth_error (l ++ [x]) (length l) = Some x.
Proof. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.
Lemma nodup_snoc (l : list nat) x : NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof. intros N I. apply NoDup_rev in N. rewrite <- (rev_involutive (l ++ [x])), rev_app_distr. apply NoDup_rev. cbn. constructor; [rewrite <- in_rev; exact I|exact N]. Qed.

Theorem names s : yrun s -> Names s.
Proof.
  induction 1 as [|s s' R [O L St At Fr Bk] S]; [split; cbn; try discriminate; constructor|].
  destruct S as [s x' sid X G _ _ N|s n h p b' sid E B Es _|s n h E|s v b' B A _|s z|s sid st q11 t rest r Eb _ _ _ _ _ _|s sid m r o _ _ _ _|s sid o _ _ _ _|s sid Ef _|s]; split;
    cbn [y_x y_own y_strm y_att y_fcur y_bcur x_got x_str x_who] in *; try assumption; try discriminate.
  - exact (nodup_snoc _ _ O N).
  - rewrite length_app, L, G. cbn. lia.
  - intros n h E. destruct (read_step _ _ X G) as (_ & _ & U). rewrite (U n h E), <- L. exists sid. split; [reflexivity|apply nth_last].
  - destruct (read_step _ _ X G) as (-> & _). clear - At. induction At as [|a b l l' H _ IH]; constructor; [exact (nth_more _ _ _ _ H)|exact IH].
  - intros j Ej. injection Ej as <-. exists (y_own s). reflexivity.
  - destruct (St n h E) as (sid' & E1 & E2). rewrite Es in E1. injection E1 as <-. apply Forall2_app; [exact At|]. constructor; [exact E2|constructor].
  - intros j Ej. injection Ej as <-. exists (y_att s). reflexivity.
  - intros j Ej. apply (Bk j). destruct v; try exact Ej; discriminate Ej.
Qed.

(** ** What is held and what was written is what was read *)
Record Holds (s : yst) : Prop := mkHolds {
  ho_ch : forall sid m r, y_ch s sid = Some (m, r) -> exists p, nth_error (y_rd s) m = Some (Rd sid p r);
  ho_wr : forall i sid p m r, nth_error (y_wr s) i = Some (Wr sid p (Some (m, r))) -> exists p', nth_error (y_rd s) m = Some (Rd sid p' r);
  ho_rd : forall m x, nth_error (y_rd s) m = Some x -> In (rd_sid x) (y_att s);
  ho_own : forall i x, nth_error (y_wr s) i = Some x -> In (wr_sid x) (y_own s) }.
Lemma snoc_inv {T : Type} (l : list T) x i y : nth_error (l ++ [x]) i = Some y -> nth_error l i = Some y \/ i = length l /\ y = x.
Proof.
  intros E. destruct (Nat.lt_ge_cases i (length l)) as [L|L]; [rewrite nth_error_app1 in E by exact L; auto|]. right.
  rewrite nth_error_app2 in E by exact L. destruct (i - length l) as [|d] eqn:D; [|destruct d; discriminate E]. injection E as ->. split; [lia|reflexivity].
Qed.
Theorem holds s : yrun s -> Holds s.
Proof.
  induction 1 as [|s s' R [C W Rd' Ow] S]; [split; cbn; try discriminate; intros [|?]; discriminate|]. pose proof (names s R) as [_ _ _ _ Fr Bk].
  destruct S as [s x' sid X G _ _ N|s n h p b' sid E B Es _|s n h E|s v b' B A _|s z|s sid st q11 t rest r Eb _ _ _ _ _ _|s sid m r o Ef _ Ec _|s sid o Ef _ _ _|s sid Ef _|s]; split;
    cbn [y_ch y_wr y_rd y_att y_own] in *; try assumption.
  - intros i x E. apply in_or_app. left. exact (Ow i x E).
  - intros m x Ex. apply in_or_app. left. exact (Rd' m x Ex).
  - intros sid' m r' E. unfold upd in E. destruct (Nat.eqb_spec sid' sid) as [->|D].
    + injection E as <- <-. eexists. apply nth_last.
    + destruct (C _ _ _ E) as (p & Ep). exists p. exact (nth_more _ _ _ _ Ep).
  - intros i sid' p m r' E. destruct (W _ _ _ _ _ E) as (p' & Ep). exists p'. exact (nth_more _ _ _ _ Ep).
  - intros m x E. apply snoc_inv in E as [E|(_ & ->)]; [exact (Rd' m x E)|]. destruct (Bk _ Eb) as (l & El). cbn. rewrite El. apply in_or_app. right. left. reflexivity.
  - intros sid' m' r' E. unfold upd in E. destruct (sid' =? sid); [discriminate E|exact (C _ _ _ E)].
  - intros i sid' p m' r' E. apply snoc_inv in E as [E|(_ & E)]; [exact (W _ _ _ _ _ E)|]. injection E as -> _ -> ->. exact (C _ _ _ Ec).
  - intros i x E. apply snoc_inv in E as [E|(_ & ->)]; [exact (Ow i x E)|]. destruct (Fr _ Ef) as (l & El). cbn. rewrite El. apply in_or_app. right. left. reflexivity.
  - intros i sid' p m' r' E. apply snoc_inv in E as [E|(_ & E)]; [exact (W _ _ _ _ _ E)|discriminate E].
  - intros i x E. apply snoc_inv in E as [E|(_ & ->)]; [exact (Ow i x E)|]. destruct (Fr _ Ef) as (l & El). cbn. rewrite El. apply in_or_app. right. left. reflexivity.
Qed.

(** ** The records, by number (IV565 to IV567)

    [ReadBy s m k]: response number [m] on the server connection was taken
    by the stream of attachment number [k].  [WrittenFor s j i]: response
    number [j] on the client connection was written by the stream of request
    number [i].  [Relayed s j m]: these two are one response. *)
Definition ReadBy (s : yst) (m k : nat) : Prop := exists x, nth_error (y_rd s) m = Some x /\ nth_error (y_att s) k = Some (rd_sid x).
Definition WrittenFor (s : yst) (j i : nat) : Prop := exists x, nth_error (y_wr s) j = Some x /\ nth_error (y_own s) i = Some (wr_sid x).
Definition Relayed (s : yst) (j m : nat) : Prop := exists x r, nth_error (y_wr s) j = Some x /\ wr_from x = Some (m, r).

Section OF.
Variable s : yst.
Hypothesis R : yrun s.
Lemma att_who k sid : nth_error (y_att s) k = Some sid <-> exists n, nth_error (x_who (y_x s)) k = Some n /\ nth_error (y_own s) n = Some sid.
Proof.
  pose proof (na_att _ (names s R)) as F. split.
  - intros E. destruct (nth_error (x_who (y_x s)) k) as [n|] eqn:En; [|apply nth_error_None in En; rewrite <- (Forall2_length F) in En; apply nth_error_None in En; congruence].
    exists n. split; [reflexivity|]. clear - F E En. revert k E En. induction F as [|a b l l' H _ IH]; intros [|k] E En; try discriminate; cbn in *; [congruence|exact (IH k E En)].
  - intros (n & En & Eo). revert k En. induction F as [|a b l l' H _ IH]; intros [|k] En; try discriminate; cbn in *; [congruence|exact (IH k En)].
Qed.
Lemma own_inj i j sid : nth_error (y_own s) i = Some sid -> nth_error (y_own s) j = Some sid -> i = j.
Proof.
  intros Ei Ej. apply (proj1 (NoDup_nth_error (y_own s)) (na_once _ (names s R))); [apply nth_error_Some; congruence|congruence].
Qed.
Lemma att_inj k l sid : nth_error (y_att s) k = Some sid -> nth_error (y_att s) l = Some sid -> k = l.
Proof.
  intros Ek El. apply att_who in Ek as (n & En & On), El as (m & Em & Om). rewrite (own_inj _ _ _ On Om) in En. exact (who_once K e (y_x s) k l m (run_x s R) En Em).
Qed.

(** One stream for each response read, one request for each written. *)
Theorem read_stream m : m < length (y_rd s) -> exists k, ReadBy s m k /\ forall k', ReadBy s m k' -> k' = k.
Proof.
  intros L. destruct (nth_error (y_rd s) m) as [x|] eqn:E; [|apply nth_error_None in E; lia]. destruct (In_nth_error _ _ (ho_rd _ (holds s R) m x E)) as (k & Ek).
  exists k. split; [exists x; auto|]. intros k' (x' & E' & Ek'). rewrite E in E'. injection E' as <-. exact (att_inj _ _ _ Ek' Ek).
Qed.
Theorem write_request j : j < length (y_wr s) -> exists i, WrittenFor s j i /\ forall i', WrittenFor s j i' -> i' = i.
Proof.
  intros L. destruct (nth_error (y_wr s) j) as [x|] eqn:E; [|apply nth_error_None in E; lia]. destruct (In_nth_error _ _ (ho_own _ (holds s R) j x E)) as (i & Ei).
  exists i. split; [exists x; auto|]. intros i' (x' & E' & Ei'). rewrite E in E'. injection E' as <-. exact (own_inj _ _ _ Ei' Ei).
Qed.

(** Both ends of a relay exist, and the value is that which was read
    (IV576). *)
Theorem relay_ends j m : Relayed s j m -> exists i k xw xr r, WrittenFor s j i /\ ReadBy s m k /\ nth_error (y_wr s) j = Some xw /\ nth_error (y_rd s) m = Some xr /\ wr_from xw = Some (m, r) /\ rd_val xr = r /\ wr_sid xw = rd_sid xr.
Proof.
  intros ([sid p fr] & r & Ew & Ef). cbn in Ef. subst fr. destruct (ho_wr _ (holds s R) _ _ _ _ _ Ew) as (p' & Er).
  destruct (write_request j ltac:(apply nth_error_Some; congruence)) as (i & Wi & _). destruct (read_stream m ltac:(apply nth_error_Some; congruence)) as (k & Rk & _).
  exists i, k, (Wr sid p (Some (m, r))), (Rd sid p' r), r. split; [exact Wi|]. split; [exact Rk|]. cbn [wr_from rd_val wr_sid rd_sid]. split; [exact Ew|]. split; [exact Er|]. auto.
Qed.

(** *** The main result (IV577) *)
Theorem relay_forwarded j m i k : Relayed s j m -> WrittenFor s j i -> ReadBy s m k -> In ((0, i), k) (fwds 0 (y_x s)).
Proof.
  intros Rl (xw & Ew & Ei) (xr & Er & Ek). destruct (relay_ends j m Rl) as (_ & _ & xw' & xr' & r & _ & _ & Ew' & Er' & _ & _ & Es).
  rewrite Ew in Ew'. injection Ew' as <-. rewrite Er in Er'. injection Er' as <-. apply att_who in Ek as (n & En & On). rewrite <- Es in On. rewrite (own_inj _ _ _ Ei On).
  apply entries_in. split; [reflexivity|exact En].
Qed.
End OF.

(** ** The order on each connection (IV573, IV578) *)
Lemma back_quiet b v b' : bstep b v b' -> ~ attaches v ->
  match v with
  | EDetach r => b_cur b' = None /\ (b_ph b' = CIdle -> rs_done r = true)
  | _ => (b_cur b' = None <-> b_cur b = None) /\ (b_ph b' = CIdle -> b_ph b = CIdle)
  end.
Proof.
  intros B A. destruct B; cbn [b_cur b_ph] in *; try (split; [tauto|tauto]); try (destruct (A I)).
  - split; [split; intros E; congruence|tauto].
  - split; [tauto|intros E; destruct (closing_not _ E)].
  - split; [reflexivity|]. destruct (keeps b s r) eqn:E; [|intros E'; destruct (closing_not _ E')]. intros _. unfold keeps in E. rewrite !andb_true_iff in E. tauto.
  - split; [tauto|discriminate].
Qed.

Lemma attach_from b p h b' : bstep b (EAttach p h) b' -> b_ph b = CIdle /\ b_cur b = None /\ b_cur b' <> None.
Proof. intros B. inversion B; subst. cbn. repeat split; try assumption. discriminate. Qed.

Record Reads (s : yst) : Prop := mkReads {
  re_cur : y_bcur s = None <-> b_cur (x_back (y_x s)) = None;
  re_sid : map rd_sid (y_rd s) = firstn (length (y_rd s)) (y_att s);
  re_on : y_bcur s <> None -> if y_res s then length (y_rd s) = length (y_att s) else S (length (y_rd s)) = length (y_att s);
  re_off : y_bcur s = None -> b_ph (x_back (y_x s)) = CIdle -> length (y_rd s) = length (y_att s);
  re_le : length (y_rd s) <= length (y_att s) }.
Lemma firstn_more {T : Type} (l : list T) x n : n <= length l -> firstn n (l ++ [x]) = firstn n l.
Proof. intros L. rewrite firstn_app. replace (n - length l) with 0 by lia. apply app_nil_r. Qed.
Lemma firstn_next {T : Type} (l : list T) x n : S n = length (l ++ [x]) -> firstn (n + 1) (l ++ [x]) = firstn n (l ++ [x]) ++ [x].
Proof.
  rewrite length_app. cbn [length]. intros L. assert (n = length l) as -> by lia. rewrite (firstn_more l x _ (le_n _)), List.firstn_all. apply firstn_all2. rewrite length_app. cbn. lia.
Qed.
Theorem reads s : r_done u = true -> yrun s -> Reads s.
Proof.
  intros U. induction 1 as [|s s' R [Cu Si On Of Le] S]; [split; cbn; [tauto|reflexivity|intros E; destruct (E eq_refl)|reflexivity|lia]|]. pose proof (na_back _ (names s R)) as Bk.
  destruct S as [s x' sid X G _ _ N|s n h p b' sid E B Es _|s n h E|s v b' B A Lk|s z|s sid st q11 t rest r Eb Ec _ Ers _ _ _|s sid m r o _ _ _ _|s sid o _ _ _ _|s sid Ef _|s]; try (split; assumption);
    unfold bcur_after; split; cbn [y_x y_bcur y_res y_rd y_att x_back] in *; try assumption.
  - destruct (read_step _ _ X G) as (_ & -> & _). exact Cu.
  - destruct (read_step _ _ X G) as (_ & -> & _). exact Of.
  - destruct (attach_from _ _ _ _ B) as (_ & _ & Ne). split; [discriminate|contradiction].
  - rewrite firstn_more by exact Le. exact Si.
  - intros _. destruct (attach_from _ _ _ _ B) as (P & C0 & _). rewrite length_app, (Of (proj2 Cu C0) P). cbn. lia.
  - discriminate.
  - rewrite length_app. lia.
  - pose proof (back_quiet _ _ _ B A) as Q. destruct v; try (rewrite Cu; symmetry; exact (proj1 Q)); destruct Q as (Q & _); tauto.
  - destruct v; try exact On. intros D. destruct (D eq_refl).
  - pose proof (back_quiet _ _ _ B A) as Q. destruct v as [| | | | | |r| |]; try (intros En P; exact (Of En (proj2 Q P))). intros _ P. destruct Lk as (Lk & _).
    specialize (Lk U (proj2 Q P)). assert (D : y_bcur s <> None) by (intros En; apply Cu in En; inversion B; congruence). specialize (On D). rewrite Lk in On. exact On.
  - assert (D : y_bcur s <> None) by congruence. specialize (On D). rewrite Ers in On. destruct (Bk _ Eb) as (l & El). rewrite map_app, length_app, Si. cbn [map length rd_sid].
    rewrite El in *. symmetry. apply firstn_next. exact On.
  - intros D. specialize (On D). rewrite Ers in On. rewrite length_app. cbn. lia.
  - intros En. congruence.
  - assert (D : y_bcur s <> None) by congruence. specialize (On D). rewrite Ers in On. rewrite length_app. cbn. lia.
Qed.
Lemma prefix_at {T S : Type} (f : S -> T) l l' : map f l = firstn (length l) l' -> forall i x, nth_error l i = Some x -> nth_error l' i = Some (f x).
Proof.
  intros E i x Ex. assert (L : i < length l) by (apply nth_error_Some; congruence). apply (map_nth_error f) in Ex. rewrite E, nth_error_firstn in Ex. apply Nat.ltb_lt in L. rewrite L in Ex. exact Ex.
Qed.
Theorem reads_in_order s m : r_done u = true -> yrun s -> m < length (y_rd s) -> ReadBy s m m.
Proof.
  intros U R L. destruct (nth_error (y_rd s) m) as [x|] eqn:E; [|apply nth_error_None in E; lia]. exists x. split; [exact E|]. exact (prefix_at rd_sid _ _ (re_sid _ (reads s U R)) _ _ E).
Qed.

Record Writes (s : yst) : Prop := mkWrites {
  wt_sid : map wr_sid (y_wr s) = firstn (length (y_wr s)) (y_own s);
  wt_on : y_fcur s <> None -> if y_fsent s then length (y_wr s) = length (y_own s) else S (length (y_wr s)) = length (y_own s);
  wt_off : y_fcur s = None -> y_fend s = false -> length (y_wr s) = length (y_own s);
  wt_le : length (y_wr s) <= length (y_own s) }.
Theorem writes s : r_next u = true -> yrun s -> Writes s.
Proof.
  intros U. induction 1 as [|s s' R [Si On Of Le] S]; [split; cbn; [reflexivity|intros E; destruct (E eq_refl)|reflexivity|lia]|]. pose proof (na_front _ (names s R)) as Fr.
  destruct S as [s x' sid X G Fn Fe N|s n h p b' sid E B Es _|s n h E|s v b' B A _|s z|s sid st q11 t rest r Eb _ _ _ _ _ _|s sid m r o Ef Es _ _|s sid o Ef Es _ _|s sid Ef Nx|s]; try (split; assumption);
    split; cbn [y_fcur y_fsent y_fend y_wr y_own] in *; try assumption; try discriminate.
  - rewrite firstn_more by exact Le. exact Si.
  - intros _. rewrite length_app, (Of Fn Fe). cbn. lia.
  - rewrite length_app. lia.
  - assert (D : y_fcur s <> None) by congruence. specialize (On D). rewrite Es in On. destruct (Fr _ Ef) as (l & El). rewrite map_app, length_app, Si. cbn [map length wr_sid]. rewrite El in *. symmetry. apply firstn_next. exact On.
  - intros D. specialize (On D). rewrite Es in On. rewrite length_app. cbn. lia.
  - intros En. congruence.
  - assert (D : y_fcur s <> None) by congruence. specialize (On D). rewrite Es in On. rewrite length_app. cbn. lia.
  - assert (D : y_fcur s <> None) by congruence. specialize (On D). rewrite Es in On. destruct (Fr _ Ef) as (l & El). rewrite map_app, length_app, Si. cbn [map length wr_sid]. rewrite El in *. symmetry. apply firstn_next. exact On.
  - intros D. specialize (On D). rewrite Es in On. rewrite length_app. cbn. lia.
  - intros En. congruence.
  - assert (D : y_fcur s <> None) by congruence. specialize (On D). rewrite Es in On. rewrite length_app. cbn. lia.
  - intros D. destruct (D eq_refl).
  - intros _ _. assert (D : y_fcur s <> None) by congruence. specialize (On D). rewrite (Nx U) in On. exact On.
  - intros D. destruct (D eq_refl).
Qed.
Theorem writes_in_order s j : r_next u = true -> yrun s -> j < length (y_wr s) -> WrittenFor s j j.
Proof.
  intros U R L. destruct (nth_error (y_wr s) j) as [x|] eqn:E; [|apply nth_error_None in E; lia]. exists x. split; [exact E|]. exact (prefix_at wr_sid _ _ (wt_sid _ (writes s U R)) _ _ E).
Qed.

(** With both: the number of a response is the number of its request on
    either connection, and the relay follows the forwarding record. *)
Theorem relay_numbers s j m : r_done u = true -> r_next u = true -> yrun s -> Relayed s j m -> In ((0, j), m) (fwds 0 (y_x s)).
Proof.
  intros U1 U2 R Rl. destruct (relay_ends s R j m Rl) as (_ & _ & xw & xr & r & _ & _ & Ew & Er & _).
  apply (relay_forwarded s R j m j m Rl); [apply (writes_in_order s j U2 R)|apply (reads_in_order s m U1 R)]; apply nth_error_Some; congruence.
Qed.
Theorem relay_up s j j' m m' : r_done u = true -> r_next u = true -> yrun s -> Relayed s j m -> Relayed s j' m' -> j < j' -> m < m'.
Proof.
  intros U1 U2 R Rl Rl' L. apply (relay_numbers s j m U1 U2 R) in Rl. apply (relay_numbers s j' m' U1 U2 R) in Rl'. apply entries_in in Rl as (_ & W), Rl' as (_ & W').
  destruct (Nat.lt_trichotomy m m') as [Q|[->|Q]]; [exact Q|rewrite W in W'; injection W' as ->; lia|]. pose proof (who_before K e (y_x s) m' m j' j (run_x s R) Q W' W). lia.
Qed.
Theorem relay_once s j j' m : r_done u = true -> r_next u = true -> yrun s -> Relayed s j m -> Relayed s j' m -> j = j'.
Proof.
  intros U1 U2 R Rl Rl'. apply (relay_numbers s j m U1 U2 R) in Rl. apply (relay_numbers s j' m U1 U2 R) in Rl'. apply entries_in in Rl as (_ & W), Rl' as (_ & W'). congruence.
Qed.

(** ** Where the octets lie (IV565, IV567) *)
Fixpoint Run (a : nat) (l : list (nat * nat)) (z : nat) : Prop := match l with [] => a = z | (x, y) :: l' => x = a /\ a < y /\ Run y l' z end.
Lemma run_snoc l : forall a z y, Run a l z -> z < y -> Run a (l ++ [(z, y)]) y.
Proof. induction l as [|(x, w) l IH]; intros a z y R L; cbn in *; [subst; auto|]. destruct R as (-> & L' & R). split; [reflexivity|]. split; [exact L'|exact (IH _ _ _ R L)]. Qed.
Record Places (s : yst) : Prop := mkPlaces {
  pl_in : Run 0 (map rd_at (y_rd s)) (y_pos s);
  pl_out : Run 0 (map wr_at (y_wr s)) (y_out s);
  pl_got : y_pos s <= length (y_in s) }.
Theorem places_ok s : yrun s -> Places s.
Proof.
  induction 1 as [|s s' R [I O G] S]; [split; cbn; auto|].
  destruct S as [s x' sid X G0 Fn Fe N|s n h p b' sid E B Es _|s n h E|s v b' B A _|s z|s sid st q11 t rest r Eb _ _ _ Es Ne _|s sid m r o Ef Es _ Lo|s sid o Ef Es _ Lo|s sid Ef Nx|s]; try (split; assumption);
    split; cbn [y_rd y_pos y_wr y_out y_in] in *; try assumption.
  - rewrite length_app. lia.
  - rewrite map_app. apply run_snoc; [exact I|]. destruct t; [contradiction|cbn; lia].
  - apply (f_equal (@length _)) in Es. rewrite length_skipn, length_app in Es. destruct t; [contradiction|]. cbn [length] in *. lia.
  - rewrite map_app. apply run_snoc; [exact O|lia].
  - rewrite map_app. apply run_snoc; [exact O|lia].
Qed.
End RUN.
