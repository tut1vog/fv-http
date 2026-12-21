(** * P3-III-C2-B (P391-P400): response-direction component Profiles

    Profiles for reading and writing responses, and for early responses,
    over the parameters of [ESBytes]: a context [Ctx] (what the request
    tells about its response: in HTTP, the method), responses [Rsp],
    bytes [B], the writer [ser], its contract [wok], close-delimited
    responses [cls], the reader [rd] and response equivalence [eqv], in
    [ESBytes]'s names and order.  [ESBytes.RdOnline] and [ESE2E]'s
    [c_ef] appear only in derivations.

    - P392 [rin], [rout], [rst]: reader events (a context, bytes, end of
      input, a poll), outputs (wait, or a response with the number of
      bytes it consumed) and state (pending contexts, unread bytes, end
      seen, still reading).  [RdP]: the reader Profile of a reader
      function [rd]; it keeps the request context of every response it
      waits for.  [RdRef]: the reference reader, whose reads are guarded
      by the framing condition [FrameOK].
    - P393 [WrP]: the writer Profile, with [ser] as its serialization.
    - P394 [rd_account]: if [rd] returns a suffix of its input
      ([RdSuffix]), the unread bytes are exactly the bytes fed after the
      consumed ones.
    - P395 [rnext_resp], [stop_silent], [eof_persist], [rd_empty_wait]:
      the lifecycle (a read, a stop after a response that does not keep
      the connection, end of input, waiting).
    - P396 [Inv], [resp_ajinv], [resp_aconf]: a [P3Async] joint
      invariant between the writer, the in-flight events and the reader.
    - P397 [resp_system]: under [ESBytes.RdOnline], the buffered
      composition of writer and reader reads, in order, responses
      equivalent to the written ones, each consuming exactly its bytes.
      [online_of_ref]: a reader refining [RdRef] that realizes [rd]
      ([RdReal]) gives [ESBytes.RdOnline]; [ref_needs_real]: refinement
      alone does not.  [online_of_components]: emptiness, prefix
      stability and sound round trip give [ESBytes.RdOnline];
      [stable_not_necessary]: stability is not necessary.
    - P398 [ERef], [ENoEmpty], [EfReal]: the early responder;
      [ef_of_component]: [ENoEmpty] and [EfReal] give [ef [] = None];
      [eref_noempty_iff]; [ef_needs_real].
    - P399 [rfc_system], [rfc_reads]: [ESBytesRFC]'s RFC writer and
      reader.
    - P400 [P3RespBaseline], [p3_resp_baseline].

    Safety direction only, finite executions, one connection, no
    close-delimited responses in the composition.  Model only.  No
    axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes P3Core P3Compose P3System P3Async.
From FvHttp Require ESBytes ESBytesRFC Response.
Import ListNotations.

(** ** P392: events, outputs, state *)
Inductive rin (Ctx B : Type) : Type := RCx (cx : Ctx) | RBy (y : list B) | REof | RPoll.
Arguments RCx {Ctx B} cx.
Arguments RBy {Ctx B} y.
Arguments REof {Ctx B}.
Arguments RPoll {Ctx B}.

Inductive rout (Rsp : Type) : Type := OWait | OResp (x : Rsp) (n : nat).
Arguments OWait {Rsp}.
Arguments OResp {Rsp} x n.

Record rst (Ctx B : Type) : Type := RS { r_cx : list Ctx; r_buf : list B; r_eof : bool; r_live : bool }.
Arguments RS {Ctx B} r_cx r_buf r_eof r_live.
Arguments r_cx {Ctx B} r.
Arguments r_buf {Ctx B} r.
Arguments r_eof {Ctx B} r.
Arguments r_live {Ctx B} r.

Inductive wev (Ctx Rsp : Type) : Type := WDisp (cx : Ctx) | WGen (x : Rsp) | WPoll.
Arguments WDisp {Ctx Rsp} cx.
Arguments WGen {Ctx Rsp} x.
Arguments WPoll {Ctx Rsp}.

Lemma srun_cons_inv' {I O} (P : @SP I O) s x xs os : SRun P s (x :: xs) os ->
  exists o os' s', os = o :: os' /\ sp_step P s x o s' /\ SRun P s' xs os'.
Proof. intros Hr. inversion Hr; subst. eexists _, _, _. split; [reflexivity|split; eassumption]. Qed.

Lemma srun_nil_inv' {I O} (P : @SP I O) s os : SRun P s [] os -> os = [].
Proof. intros Hr. inversion Hr. reflexivity. Qed.

Lemma skipn_len_app {A} (u v : list A) : skipn (length u) (u ++ v) = v.
Proof. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.

Lemma skipn_app_le {A} n (l m : list A) : n <= length l -> skipn n (l ++ m) = skipn n l ++ m.
Proof. intros L. rewrite skipn_app. replace (n - length l) with 0 by lia. reflexivity. Qed.

Section Resp.
  Context {Ctx Rsp B : Type}.
  Variables (ser : Ctx -> Rsp -> list B) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
  Variable rd : Ctx -> bool -> list B -> option (Rsp * list B * bool).
  Variable eqv : Rsp -> Rsp -> Prop.

  Definition RdOnline : Prop := ESBytes.RdOnline Rsp B Ctx ser wok cls rd eqv.

  (** The state after an event, before any read. *)
  Definition rfeed (s : rst Ctx B) (e : rin Ctx B) : rst Ctx B :=
    match e with
    | RCx cx => RS (r_cx s ++ [cx]) (r_buf s) (r_eof s) (r_live s)
    | RBy y => RS (r_cx s) (r_buf s ++ y) (r_eof s) (r_live s)
    | REof => RS (r_cx s) (r_buf s) true (r_live s)
    | RPoll => s
    end.

  Definition tryrd (s : rst Ctx B) : rout Rsp * rst Ctx B :=
    if r_live s then
      match r_cx s with
      | cx :: cxs =>
          match rd cx (r_eof s) (r_buf s) with
          | Some (x, rest, kp) => (OResp x (length (r_buf s) - length rest), RS cxs rest (r_eof s) kp)
          | None => (OWait, s)
          end
      | [] => (OWait, s)
      end
    else (OWait, s).

  Definition rnext (s : rst Ctx B) (e : rin Ctx B) : rout Rsp * rst Ctx B := tryrd (rfeed s e).
  Definition r0 : rst Ctx B := RS [] [] false true.

  (** P392: the reader Profile of [rd]. *)
  Definition RdP : @SP (rin Ctx B) (rout Rsp) := mkSP (rst Ctx B) (fun s => s = r0) (fun s e o s' => rnext s e = (o, s')).

  Fixpoint rrun (s : rst Ctx B) (xs : list (rin Ctx B)) : list (rout Rsp) * rst Ctx B :=
    match xs with
    | [] => ([], s)
    | e :: xs' => let '(o, s1) := rnext s e in let '(os, s2) := rrun s1 xs' in (o :: os, s2)
    end.

  Theorem rrun_srun s xs os : SRun RdP s xs os <-> os = fst (rrun s xs).
  Proof.
    split.
    - induction 1 as [s|s e o s1 xs os St _ IH]; [reflexivity|]. cbn in St |- *. rewrite St.
      destruct (rrun s1 xs) as (os1 & s2). cbn in IH |- *. rewrite IH. reflexivity.
    - revert s os. induction xs as [|e xs IH]; intros s os E; cbn in E; [subst; constructor|].
      destruct (rnext s e) as (o & s1) eqn:Hn. destruct (rrun s1 xs) as (os1 & s2) eqn:Hr. cbn in E. subst os.
      apply (SCons RdP s e o s1); [exact Hn|]. apply IH. rewrite Hr. reflexivity.
  Qed.

  (** ** P394: accounting *)
  Definition fed1 (e : rin Ctx B) : list B := match e with RBy y => y | _ => [] end.
  Definition fed (xs : list (rin Ctx B)) : list B := concat (map fed1 xs).
  Definition used1 (o : rout Rsp) : nat := match o with OResp _ n => n | OWait => 0 end.
  Definition used (os : list (rout Rsp)) : nat := fold_right (fun o a => used1 o + a) 0 os.

  Definition RdSuffix : Prop := forall cx eof w x rest kp, rd cx eof w = Some (x, rest, kp) -> exists u, w = u ++ rest.

  Lemma tryrd_account s o s' : RdSuffix -> tryrd s = (o, s') ->
    r_buf s' = skipn (used1 o) (r_buf s) /\ used1 o <= length (r_buf s).
  Proof.
    intros Sf. unfold tryrd. destruct (r_live s); [|intros E; injection E as <- <-; cbn; split; [reflexivity|lia]].
    destruct (r_cx s) as [|cx cxs]; [intros E; injection E as <- <-; cbn; split; [reflexivity|lia]|].
    destruct (rd cx (r_eof s) (r_buf s)) as [((x & rest) & kp)|] eqn:Er; [|intros E; injection E as <- <-; cbn; split; [reflexivity|lia]].
    intros E. injection E as <- <-. cbn. destruct (Sf _ _ _ _ _ _ Er) as (u & Eu). rewrite Eu, length_app.
    replace (length u + length rest - length rest) with (length u) by lia. split; [symmetry; apply skipn_len_app|lia].
  Qed.

  Theorem rd_account : RdSuffix -> forall xs s, r_buf (snd (rrun s xs)) = skipn (used (fst (rrun s xs))) (r_buf s ++ fed xs) /\
    used (fst (rrun s xs)) <= length (r_buf s ++ fed xs).
  Proof.
    intros Sf xs. induction xs as [|e xs IH]; intros s.
    - cbn. rewrite app_nil_r. split; [reflexivity|lia].
    - cbn [rrun]. destruct (rnext s e) as (o & s1) eqn:Hn. destruct (rrun s1 xs) as (os & s2) eqn:Hr. cbn [fst snd].
      destruct (IH s1) as (A & L). rewrite Hr in A, L. cbn [fst snd] in A, L.
      destruct (tryrd_account (rfeed s e) o s1 Sf Hn) as (A1 & L1).
      assert (Fe : r_buf (rfeed s e) = r_buf s ++ fed1 e) by (destruct e; cbn; rewrite ?app_nil_r; reflexivity).
      rewrite Fe in A1, L1. rewrite A1 in A, L. rewrite <- (skipn_app_le _ _ (fed xs) L1), skipn_skipn in A.
      rewrite length_app, length_skipn in L.
      change (used (o :: os)) with (used1 o + used os). change (fed (e :: xs)) with (fed1 e ++ fed xs).
      rewrite A, app_assoc. split; [f_equal; lia|rewrite !length_app in *; lia].
  Qed.

  (** ** P395: lifecycle *)
  Theorem rnext_resp s e x n s' : rnext s e = (OResp x n, s') ->
    r_live s = true /\ exists cx cxs rest kp, r_cx (rfeed s e) = cx :: cxs /\
      rd cx (r_eof (rfeed s e)) (r_buf (rfeed s e)) = Some (x, rest, kp) /\
      s' = RS cxs rest (r_eof (rfeed s e)) kp /\ n = length (r_buf (rfeed s e)) - length rest.
  Proof.
    unfold rnext, tryrd. assert (Lv : r_live (rfeed s e) = r_live s) by (destruct e; reflexivity). rewrite Lv.
    destruct (r_live s); [|discriminate]. destruct (r_cx (rfeed s e)) as [|cx cxs]; [discriminate|].
    destruct (rd cx _ _) as [((x0 & rest) & kp)|] eqn:Er; [|discriminate]. intros E. injection E as <- <- <-.
    split; [reflexivity|]. exists cx, cxs, rest, kp. auto.
  Qed.

  (** A reader that stopped (after a response that does not keep the
      connection) reads nothing more; it still keeps the bytes. *)
  Theorem stop_silent s e o s' : r_live s = false -> rnext s e = (o, s') -> o = OWait /\ r_live s' = false.
  Proof.
    intros Lv. unfold rnext, tryrd. assert (L : r_live (rfeed s e) = r_live s) by (destruct e; reflexivity).
    rewrite L, Lv. intros E. injection E as <- <-. split; [reflexivity|rewrite L; exact Lv].
  Qed.

  Theorem eof_persist s e o s' : r_eof s = true -> rnext s e = (o, s') -> r_eof s' = true.
  Proof.
    intros Ef. unfold rnext, tryrd. assert (L : r_eof (rfeed s e) = true) by (destruct e; cbn; auto).
    destruct (r_live (rfeed s e)); [|intros E; injection E as _ <-; exact L].
    destruct (r_cx (rfeed s e)) as [|cx cxs]; [intros E; injection E as _ <-; exact L|].
    destruct (rd cx _ _) as [((x & rest) & kp)|]; intros E; injection E as _ <-; [exact L|exact L].
  Qed.

  (** With no unread bytes the reader waits (the first half of
      [ESBytes.RdOnline]). *)
  Theorem rd_empty_wait s e o s' : (forall cx eof, rd cx eof [] = None) -> r_buf (rfeed s e) = [] ->
    rnext s e = (o, s') -> o = OWait.
  Proof.
    intros Ne Eb. unfold rnext, tryrd. destruct (r_live (rfeed s e)); [|intros E; injection E as <- _; reflexivity].
    destruct (r_cx (rfeed s e)) as [|cx cxs]; [intros E; injection E as <- _; reflexivity|].
    rewrite Eb, Ne. intros E. injection E as <- _. reflexivity.
  Qed.

  (** ** P393: the writer *)
  (** The writer: [WDisp cx] dispatches a request with context [cx] and
      tells the reader its context; [WGen x] writes the response to the
      oldest dispatched request, with that request's context. *)
  Definition WrP : @SP (wev Ctx Rsp) (rin Ctx B) :=
    mkSP (list Ctx) (fun p => p = [])
      (fun p e m p' => match e with
        | WDisp cx => m = RCx cx /\ p' = p ++ [cx]
        | WGen x => exists cx, p = cx :: p' /\ wok cx x /\ cls cx x = false /\ m = RBy (ser cx x)
        | WPoll => m = RPoll /\ p' = p
        end).

  (** The system reference: responses are read in order, each equivalent
      to the written one and consuming exactly its bytes. *)
  Definition QR : @SP (option (wev Ctx Rsp)) (option (rout Rsp)) :=
    mkSP (list Ctx * list (Ctx * Rsp)) (fun u => u = ([], []))
      (fun u e o u' => match e, o with
        | Some (WDisp cx), None => u' = (fst u ++ [cx], snd u)
        | Some (WGen x), None => exists cx, fst u = cx :: fst u' /\ snd u' = snd u ++ [(cx, x)] /\ wok cx x /\ cls cx x = false
        | Some WPoll, None => u' = u
        | None, Some OWait => u' = u
        | None, Some (OResp x' n) => fst u' = fst u /\ exists cx x, snd u = (cx, x) :: snd u' /\ eqv x' x /\ n = length (ser cx x)
        | _, _ => False
        end).

  (** ** P396: the joint invariant *)
  Definition sers (l : list (Ctx * Rsp)) : list B := concat (map (fun p => ser (fst p) (snd p)) l).
  Definition ctxs (q : list (rin Ctx B)) : list Ctx := concat (map (fun e => match e with RCx c => [c] | _ => [] end) q).

  Definition Inv (w : list Ctx) (q : list (rin Ctx B)) (r : rst Ctx B) (u : list Ctx * list (Ctx * Rsp)) : Prop :=
    fst u = w /\ r_buf r ++ fed q = sers (snd u) /\ r_cx r ++ ctxs q = map fst (snd u) ++ w /\ r_eof r = false /\
    Forall (fun p => wok (fst p) (snd p) /\ cls (fst p) (snd p) = false) (snd u) /\ (forall e, In e q -> e <> REof).

  Lemma fed_app q1 q2 : fed (q1 ++ q2) = fed q1 ++ fed q2.
  Proof. unfold fed. rewrite map_app, concat_app. reflexivity. Qed.
  Lemma ctxs_app q1 q2 : ctxs (q1 ++ q2) = ctxs q1 ++ ctxs q2.
  Proof. unfold ctxs. rewrite map_app, concat_app. reflexivity. Qed.
  Lemma sers_app l1 l2 : sers (l1 ++ l2) = sers l1 ++ sers l2.
  Proof. unfold sers. rewrite map_app, concat_app. reflexivity. Qed.

  Lemma inv_left w q r u e m w' : Inv w q r u -> sp_step WrP w e m w' ->
    exists u', Inv w' (q ++ [m]) r u' /\ sp_step QR u (Some e) None u'.
  Proof.
    intros (Eu & Eb & Ec & Ef & Fw & Nq) St. destruct e as [cx|x|]; cbn in St.
    - destruct St as (-> & ->). exists (w ++ [cx], snd u). split; [|cbn; rewrite Eu; reflexivity].
      split; [reflexivity|]. split; [rewrite fed_app, app_assoc, Eb; cbn; apply app_nil_r|].
      split; [rewrite ctxs_app, app_assoc, Ec, <- app_assoc; reflexivity|]. split; [exact Ef|]. split; [exact Fw|].
      intros e' I. apply in_app_or in I as [I|[<-|[]]]; [exact (Nq _ I)|discriminate].
    - destruct St as (cx & -> & Ok & Cl & ->). exists (w', snd u ++ [(cx, x)]). split.
      + unfold Inv; cbn [fst snd]. split; [reflexivity|]. split; [rewrite fed_app, app_assoc, Eb, sers_app; cbn; rewrite !app_nil_r; reflexivity|].
        split; [rewrite ctxs_app, app_assoc, Ec, map_app; cbn; rewrite app_nil_r, <- app_assoc; reflexivity|]. split; [exact Ef|].
        split; [apply Forall_app; split; [exact Fw|constructor; [split; assumption|constructor]]|].
        intros e' I. apply in_app_or in I as [I|[<-|[]]]; [exact (Nq _ I)|discriminate].
      + exists cx. split; [rewrite Eu; reflexivity|split; [reflexivity|split; assumption]].
    - destruct St as (-> & ->). exists u. split; [|reflexivity].
      split; [exact Eu|]. split; [rewrite fed_app, app_assoc, Eb; cbn; apply app_nil_r|].
      split; [rewrite ctxs_app, app_assoc, Ec; cbn; rewrite !app_nil_r; reflexivity|]. split; [exact Ef|]. split; [exact Fw|].
      intros e' I. apply in_app_or in I as [I|[<-|[]]]; [exact (Nq _ I)|discriminate].
  Qed.

  Lemma inv_try w q r u o r' : RdOnline -> Inv w q r u -> tryrd r = (o, r') ->
    exists u', Inv w q r' u' /\ sp_step QR u None (Some o) u'.
  Proof.
    intros (Ne & On) Hi. pose proof Hi as (Eu & Eb & Ec & Ef & Fw & Nq). unfold tryrd.
    destruct (r_live r); [|intros E; injection E as <- <-; exists u; split; [exact Hi|reflexivity]].
    destruct (r_cx r) as [|cx cxs] eqn:Ecx; [intros E; injection E as <- <-; exists u; split; [exact Hi|reflexivity]|].
    destruct (rd cx (r_eof r) (r_buf r)) as [((x' & rest) & kp)|] eqn:Er; [|intros E; injection E as <- <-; exists u; split; [exact Hi|reflexivity]].
    intros E. injection E as <- <-. rewrite Ef in Er. destruct (snd u) as [|(c0 & x0) un] eqn:Eun.
    - cbn in Eb. apply app_eq_nil in Eb as (Eb & _). rewrite Eb, Ne in Er. discriminate Er.
    - cbn in Ec. injection Ec as Ec0 Ec1. subst c0. apply Forall_cons_iff in Fw as ((Ok & Cl) & Fw').
      cbn in Ok, Cl. unfold sers in Eb. cbn in Eb. fold (sers un) in Eb.
      destruct (On cx x0 (sers un) (r_buf r) (fed q) false x' rest kp Ok (fun H => ltac:(rewrite Cl in H; discriminate)) Eb
                  (fun H => ltac:(discriminate)) Er) as (Eq & Er').
      assert (Ln : length (r_buf r) - length rest = length (ser cx x0)).
      { apply (f_equal (@length B)) in Eb. apply (f_equal (@length B)) in Er'. rewrite !length_app in Eb. rewrite !length_app in Er'. lia. }
      exists (w, un). split.
      + split; [reflexivity|]. split; [exact Er'|]. split; [cbn; exact Ec1|]. split; [exact Ef|]. split; [exact Fw'|exact Nq].
      + cbn. split; [rewrite Eu; reflexivity|]. exists cx, x0. split; [exact Eun|]. split; [exact Eq|exact Ln].
  Qed.

  Lemma inv_right w e q r u o r' : RdOnline -> Inv w (e :: q) r u -> rnext r e = (o, r') ->
    exists u', Inv w q r' u' /\ sp_step QR u None (Some o) u'.
  Proof.
    intros On (Eu & Eb & Ec & Ef & Fw & Nq) Hn. apply (inv_try w q (rfeed r e) u o r' On); [|exact Hn].
    assert (Ne : e <> REof) by (apply Nq; left; reflexivity).
    split; [exact Eu|]. split; [|split; [|split; [|split; [exact Fw|intros e' I; apply Nq; right; exact I]]]].
    - destruct e; cbn in *; rewrite ?app_assoc; exact Eb || (rewrite <- app_assoc; exact Eb) || congruence.
    - destruct e; cbn in *; rewrite ?app_nil_r in *; try exact Ec; rewrite <- app_assoc; exact Ec.
    - destruct e; cbn; [exact Ef|exact Ef|congruence|exact Ef].
  Qed.

  Definition RJ (w : list Ctx) (q : list (rin Ctx B)) (r : rst Ctx B) : Prop := exists u, Inv w q r u.
  Definition RRQ (s : list Ctx * list (rin Ctx B) * rst Ctx B) (u : list Ctx * list (Ctx * Rsp)) : Prop :=
    let '(w, q, r) := s in Inv w q r u.

  Theorem resp_ajinv : RdOnline -> AJointInv WrP RdP RJ.
  Proof.
    intros On. split.
    - intros w r Iw Ir. cbn in Iw, Ir. subst w r. exists ([], []). repeat split; try reflexivity; [constructor|intros e []].
    - intros w q r x m w' (u & Hi) St. destruct (inv_left w q r u x m w' Hi St) as (u' & Hi' & _). exists u'. exact Hi'.
    - intros w m q r o r' (u & Hi) St. destruct (inv_right w m q r u o r' On Hi St) as (u' & Hi' & _). exists u'. exact Hi'.
  Qed.

  Theorem resp_aconf : RdOnline -> AConf WrP RdP QR RJ RRQ.
  Proof.
    intros On. split; [|split].
    - intros w r Iw Ir. cbn in Iw, Ir. subst w r. exists ([], []). split; [reflexivity|].
      repeat split; try reflexivity; [constructor|intros e []].
    - intros w q r u x m w' _ Hi St. destruct (inv_left w q r u x m w' Hi St) as (u' & Hi' & Sq). exists u'. split; [exact Sq|exact Hi'].
    - intros w m q r u o r' _ Hi St. destruct (inv_right w m q r u o r' On Hi St) as (u' & Hi' & Sq). exists u'. split; [exact Sq|exact Hi'].
  Qed.

  (** ** P397 *)
  Theorem resp_system : RdOnline -> SObsLe (aseq WrP RdP) QR.
  Proof. intros On. exact (async_trace WrP RdP QR RJ RRQ (resp_ajinv On) (resp_aconf On)). Qed.

  (** The reference reader: a read is allowed only where the framing
      condition holds. *)
  Definition FrameOK (cx : Ctx) (eof : bool) (w : list B) (x' : Rsp) (n : nat) : Prop :=
    w <> [] /\ n <= length w /\
    forall x y z, wok cx x -> (cls cx x = true -> y = []) -> w ++ z = ser cx x ++ y -> (eof = true -> z = []) ->
      eqv x' x /\ skipn n w ++ z = y.

  Definition RdRef : @SP (rin Ctx B) (rout Rsp) :=
    mkSP (rst Ctx B) (fun s => s = r0)
      (fun s e o s' => let s1 := rfeed s e in
        (o = OWait /\ s' = s1) \/
        (exists cx cxs x n kp, r_live s1 = true /\ r_cx s1 = cx :: cxs /\ FrameOK cx (r_eof s1) (r_buf s1) x n /\
           o = OResp x n /\ s' = RS cxs (skipn n (r_buf s1)) (r_eof s1) kp)).

  Definition RFeed (cx : Ctx) (w : list B) (eof : bool) : list (rin Ctx B) :=
    RCx cx :: RBy w :: (if eof then [REof] else []).

  (** [rd]'s answers are answers of the reader Profile. *)
  Definition RdReal (P : @SP (rin Ctx B) (rout Rsp)) : Prop :=
    forall cx eof w x rest kp, rd cx eof w = Some (x, rest, kp) ->
      exists n os, rest = skipn n w /\ SObs P (RFeed cx w eof) (os ++ [OResp x n]).

  Lemma ref_feed cx w eof os x n : SObs RdRef (RFeed cx w eof) (os ++ [OResp x n]) -> FrameOK cx eof w x n.
  Proof.
    intros (s & Is & Hr). cbn in Is. subst s. unfold RFeed in Hr.
    destruct (srun_cons_inv' _ _ _ _ _ Hr) as (o1 & os1 & s1 & E1 & St1 & R1). cbn in St1.
    destruct St1 as [(_ & ->)|(c & cs & x1 & n1 & k1 & _ & _ & (F1 & _) & _)]; [|destruct (F1 eq_refl)].
    destruct (srun_cons_inv' _ _ _ _ _ R1) as (o2 & os2 & s2 & E2 & St2 & R2). cbn in St2.
    destruct eof.
    - destruct (srun_cons_inv' _ _ _ _ _ R2) as (o3 & os3 & s3 & E3 & St3 & R3). apply srun_nil_inv' in R3. subst os3.
      subst os2 os1. assert (O3 : o3 = OResp x n).
      { destruct os as [|a os]; [discriminate E1|]. injection E1 as _ E1. destruct os as [|b os]; [discriminate E1|].
        injection E1 as _ E1. destruct os as [|c os]; [injection E1 as <-; reflexivity|destruct os; discriminate E1]. }
      subst o3. cbn in St3. destruct St2 as [(_ & ->)|(c & cs & x2 & n2 & k2 & _ & Ec & _ & _ & ->)].
      + destruct St3 as [(E & _)|(c & cs & x3 & n3 & k3 & _ & Ec & F & E & _)]; [discriminate E|].
        injection Ec as <- _. injection E as <- <-. cbn in F. exact F.
      + cbn in Ec. injection Ec as <- <-. destruct St3 as [(E & _)|(c & cs & x3 & n3 & k3 & _ & Ec & _)]; [discriminate E|discriminate Ec].
    - apply srun_nil_inv' in R2. subst os2 os1. assert (O2 : o2 = OResp x n).
      { destruct os as [|a os]; [discriminate E1|]. injection E1 as _ E1. destruct os as [|b os]; [injection E1 as <-; reflexivity|destruct os; discriminate E1]. }
      subst o2. destruct St2 as [(E & _)|(c & cs & x2 & n2 & k2 & _ & Ec & F & E & _)]; [discriminate E|].
      injection Ec as <- _. injection E as <- <-. cbn in F. exact F.
  Qed.

  Theorem online_of_ref P : SObsLe P RdRef -> RdReal P -> RdOnline.
  Proof.
    intros L Rl. split.
    - intros cx eof. destruct (rd cx eof []) as [((x & rest) & kp)|] eqn:E; [|reflexivity].
      destruct (Rl _ _ _ _ _ _ E) as (n & os & _ & O). destruct (ref_feed _ _ _ _ _ _ (L _ _ O)) as (Nn & _). contradiction.
    - intros cx x y w z eof x' rest kp Ok Cl Ew Ez Er. destruct (Rl _ _ _ _ _ _ Er) as (n & os & -> & O).
      destruct (ref_feed _ _ _ _ _ _ (L _ _ O)) as (_ & _ & F). exact (F x y z Ok Cl Ew Ez).
  Qed.

  Lemma rnext_wait s e s' : rnext s e = (OWait, s') -> s' = rfeed s e.
  Proof.
    unfold rnext, tryrd. destruct (r_live (rfeed s e)); [|intros E; injection E as <-; reflexivity].
    destruct (r_cx (rfeed s e)) as [|cx cxs]; [intros E; injection E as <-; reflexivity|].
    destruct (rd cx _ _) as [((x & rest) & kp)|]; [discriminate|intros E; injection E as <-; reflexivity].
  Qed.

  (** The reader Profile of an online reader that returns suffixes
      refines the reference reader. *)
  Theorem rdp_refines : RdOnline -> RdSuffix -> SObsLe RdP RdRef.
  Proof.
    intros (Ne & On) Sf. apply (stepsim_sobs RdP RdRef (fun s t => s = t)). split.
    - intros s Is. exists s. split; [exact Is|reflexivity].
    - intros s t e o s' <- St. cbn in St. exists s'. split; [|reflexivity]. destruct o as [|x n].
      + left. split; [reflexivity|exact (rnext_wait _ _ _ St)].
      + right. destruct (rnext_resp s e x n s' St) as (Lv & cx & cxs & rest & kp & Ec & Er & -> & ->).
        destruct (Sf _ _ _ _ _ _ Er) as (u & Eu).
        assert (Lv' : r_live (rfeed s e) = true) by (destruct e; exact Lv).
        exists cx, cxs, x, (length (r_buf (rfeed s e)) - length rest), kp.
        split; [exact Lv'|]. split; [exact Ec|]. split; [|split; [reflexivity|]].
        * split; [intros E; rewrite E, Ne in Er; discriminate Er|]. split; [lia|].
          intros x0 y z Ok Cl Ew Ez. destruct (On cx x0 y _ z _ x rest kp Ok Cl Ew Ez Er) as (Eq & Ey). split; [exact Eq|].
          rewrite Eu, length_app. replace (length u + length rest - length rest) with (length u) by lia. rewrite skipn_len_app. exact Ey.
        * rewrite Eu, length_app. replace (length u + length rest - length rest) with (length u) by lia. rewrite skipn_len_app. reflexivity.
  Qed.

  (** ** P397: a decomposition of [RdOnline] into reader-only and
      writer-reader properties *)
  Definition RdEmpty : Prop := forall cx eof, rd cx eof [] = None.
  Definition RdStable : Prop := forall cx w z x rest kp, rd cx false w = Some (x, rest, kp) -> rd cx false (w ++ z) = Some (x, rest ++ z, kp).
  Definition RdRoundS : Prop := forall cx x y eof x' rest kp, wok cx x -> (cls cx x = true -> y = []) ->
    rd cx eof (ser cx x ++ y) = Some (x', rest, kp) -> eqv x' x /\ rest = y.

  Theorem online_of_components : RdEmpty -> RdStable -> RdRoundS -> RdOnline.
  Proof.
    intros Ne St Rt. split; [exact Ne|]. intros cx x y w z eof x' rest kp Ok Cl Ew Ez Er. destruct eof.
    - assert (Z := Ez eq_refl). subst z. rewrite app_nil_r in Ew |- *. subst w. exact (Rt _ _ _ _ _ _ _ Ok Cl Er).
    - pose proof (St _ _ z _ _ _ Er) as E. rewrite Ew in E. exact (Rt _ _ _ _ _ _ _ Ok Cl E).
  Qed.

  Theorem rounds_of_online : RdOnline -> RdEmpty /\ RdRoundS.
  Proof.
    intros (Ne & On). split; [exact Ne|]. intros cx x y eof x' rest kp Ok Cl Er.
    destruct (On cx x y (ser cx x ++ y) [] eof x' rest kp Ok Cl (app_nil_r _) (fun _ => eq_refl) Er) as (E & R).
    rewrite app_nil_r in R. exact (conj E R).
  Qed.
End Resp.

(** ** P397: what cannot be dropped *)
(** A reader that refines the reference but realizes no [rd]: the
    refinement alone says nothing about [rd]. *)
Definition silent : @SP (rin unit bool) (rout unit) := mkSP unit (fun _ => True) (fun _ _ o _ => o = OWait).
Definition rd_bad (_ : unit) (_ : bool) (_ : list bool) : option (unit * list bool * bool) := Some (tt, [], true).

Theorem ref_needs_real :
  SObsLe silent (RdRef (fun _ _ => [true]) (fun _ _ => True) (fun _ _ => false) eq) /\
  ~ RdOnline (fun _ _ => [true]) (fun _ _ => True) (fun _ _ => false) rd_bad eq.
Proof.
  split.
  - apply (stepsim_sobs _ _ (fun _ _ => True)). split.
    + intros s _. exists r0. split; reflexivity.
    + intros s u e o s' _ St. cbn in St. subst o. exists (rfeed u e). split; [left; split; reflexivity|exact I].
  - intros (Ne & _). specialize (Ne tt false). discriminate Ne.
Qed.

(** A reader that answers only when the bytes are exactly one write:
    online, but not prefix-stable. *)
Definition rd_exact (_ : unit) (_ : bool) (w : list bool) : option (unit * list bool * bool) :=
  match w with [true] => Some (tt, [], true) | _ => None end.

Theorem stable_not_necessary :
  RdOnline (fun _ _ => [true]) (fun _ _ => True) (fun _ _ => false) rd_exact eq /\
  ~ RdStable rd_exact.
Proof.
  split.
  - split; [intros [] eof; reflexivity|].
    intros [] [] y w z eof [] rest kp _ _ Ew _ Er. unfold rd_exact in Er.
    destruct w as [|[|] [|]]; try discriminate Er. injection Er as <- _. cbn in Ew. injection Ew as Ew. split; [reflexivity|exact Ew].
  - intros St. specialize (St tt [true] [true] tt [] true eq_refl). discriminate St.
Qed.

(** ** P398: early responses *)
Section Early.
  Context {B P : Type}.

  (** The early responder decides on the unread request bytes. *)
  Definition ERef (ef : list B -> option P) : @SP (list B) (option P) :=
    mkSP (list B) (fun b => b = []) (fun b y o b' => b' = b ++ y /\ o = ef (b ++ y)).

  Definition ENoEmpty (E : @SP (list B) (option P)) : Prop :=
    forall ys os p, SObs E ys (os ++ [Some p]) -> concat ys <> [].
  Definition EfReal (E : @SP (list B) (option P)) (ef : list B -> option P) : Prop :=
    forall w p, ef w = Some p -> exists ys os, concat ys = w /\ SObs E ys (os ++ [Some p]).

  Theorem ef_of_component E ef : ENoEmpty E -> EfReal E ef -> ef [] = None.
  Proof.
    intros N Rl. destruct (ef []) as [p|] eqn:Ep; [|reflexivity].
    destruct (Rl _ _ Ep) as (ys & os & Ey & O). destruct (N _ _ _ O Ey).
  Qed.

  Theorem eref_real ef : EfReal (ERef ef) ef.
  Proof.
    intros w p E. exists [w], []. split; [cbn; apply app_nil_r|]. exists []. split; [reflexivity|].
    apply (SCons (ERef ef) [] w (Some p) w); [split; [reflexivity|exact (eq_sym E)]|constructor].
  Qed.

  Lemma eref_empty ef ys : forall os, concat ys = [] -> SRun (ERef ef) [] ys os -> Forall (fun o => o = ef []) os.
  Proof.
    induction ys as [|y ys IH]; intros os Ec Hr; [apply srun_nil_inv' in Hr; subst; constructor|].
    cbn in Ec. apply app_eq_nil in Ec as (-> & Ec). destruct (srun_cons_inv' _ _ _ _ _ Hr) as (o & os' & s' & -> & (-> & ->) & R').
    constructor; [reflexivity|exact (IH _ Ec R')].
  Qed.

  Theorem eref_noempty_iff ef : ENoEmpty (ERef ef) <-> ef [] = None.
  Proof.
    split.
    - intros N. destruct (ef []) as [p|] eqn:Ep; [|reflexivity]. exfalso.
      apply (N [[]] [] p); [|reflexivity]. exists []. split; [reflexivity|].
      apply (SCons (ERef ef) [] [] (Some p) []); [split; [reflexivity|exact (eq_sym Ep)]|constructor].
    - intros Ne ys os p (s & Is & Hr) Ec. cbn in Is. subst s. pose proof (eref_empty ef ys _ Ec Hr) as F.
      apply Forall_app in F as (_ & F). inversion F as [|a l Ea _]; subst. rewrite Ne in Ea. discriminate Ea.
  Qed.
End Early.

(** Without realization the component property says nothing about [ef]. *)
Definition equiet : @SP (list bool) (option unit) := mkSP unit (fun _ => True) (fun _ _ o _ => o = None).

Theorem ef_needs_real : ENoEmpty equiet /\ (fun _ : list bool => Some tt) [] <> None.
Proof.
  split; [|discriminate]. intros ys os p (s & _ & Hr) _.
  assert (F : forall s xs os, SRun equiet s xs os -> forall o, In o os -> o = None).
  { induction 1 as [|s0 x o0 s1 xs0 os0 St _ IH]; intros o' I; [destruct I|]. destruct I as [<-|I]; [exact St|exact (IH _ I)]. }
  assert (I : In (Some p) (os ++ [Some p])) by (apply in_or_app; right; left; reflexivity).
  discriminate (F _ _ _ Hr _ I).
Qed.

(** ** P399: the RFC writer and reader *)
Theorem rfc_system :
  SObsLe (aseq (WrP ESBytesRFC.ser_rfc ESBytesRFC.rwok ESBytesRFC.rcls) (RdP ESBytesRFC.rd_rfc))
         (QR ESBytesRFC.ser_rfc ESBytesRFC.rwok ESBytesRFC.rcls Response.rsp_sim).
Proof. exact (resp_system _ _ _ _ _ ESBytesRFC.rfc_online). Qed.

(** A written response is read, with its context. *)
Theorem rfc_reads m r : ESBytesRFC.rwok m r ->
  exists r', Response.rsp_sim r r' /\
    SObs (RdP ESBytesRFC.rd_rfc) [RCx m; RBy (ESBytesRFC.ser_rfc m r)] [OWait; OResp r' (length (ESBytesRFC.ser_rfc m r))].
Proof.
  intros Ok. destruct (ESBytesRFC.rfc_read_written m r false [] Ok) as (r' & kp & E & S). rewrite app_nil_r in E.
  exists r'. split; [exact S|]. exists r0. split; [reflexivity|].
  apply (SCons (RdP ESBytesRFC.rd_rfc) r0 (RCx m) OWait (RS [m] [] false true)).
  { change (rnext ESBytesRFC.rd_rfc r0 (RCx m) = (OWait, RS [m] [] false true)).
    unfold rnext, tryrd, rfeed, r0. cbn [r_cx r_buf r_eof r_live app]. rewrite ESBytesRFC.rd_rfc_nil. reflexivity. }
  apply (SCons (RdP ESBytesRFC.rd_rfc) _ (RBy (ESBytesRFC.ser_rfc m r)) _ (RS [] [] false kp)); [|constructor].
  change (rnext ESBytesRFC.rd_rfc (RS [m] [] false true) (RBy (ESBytesRFC.ser_rfc m r)) =
          (OResp r' (length (ESBytesRFC.ser_rfc m r)), RS [] [] false kp)).
  unfold rnext, tryrd, rfeed. cbn [r_cx r_buf r_eof r_live app]. rewrite E. cbn [length]. rewrite Nat.sub_0_r. reflexivity.
Qed.

(** ** P400: summary *)
Definition P3RespBaseline : Prop :=
  (forall (Ctx Rsp B : Type) ser wok cls (rd : Ctx -> bool -> list B -> option (Rsp * list B * bool)) eqv,
     RdOnline ser wok cls rd eqv -> SObsLe (aseq (WrP ser wok cls) (RdP rd)) (QR ser wok cls eqv)) /\
  (forall (Ctx Rsp B : Type) ser wok cls (rd : Ctx -> bool -> list B -> option (Rsp * list B * bool)) eqv P,
     SObsLe P (RdRef ser wok cls eqv) -> RdReal rd P -> RdOnline ser wok cls rd eqv) /\
  (forall (Ctx Rsp B : Type) ser wok cls (rd : Ctx -> bool -> list B -> option (Rsp * list B * bool)) (eqv : Rsp -> Rsp -> Prop),
     RdEmpty rd -> RdStable rd -> RdRoundS ser wok cls rd eqv -> RdOnline ser wok cls rd eqv) /\
  (forall (Ctx Rsp B : Type) (rd : Ctx -> bool -> list B -> option (Rsp * list B * bool)) xs s, RdSuffix rd ->
     r_buf (snd (rrun rd s xs)) = skipn (used (fst (rrun rd s xs))) (r_buf s ++ fed xs)) /\
  (forall (B P : Type) (E : @SP (list B) (option P)) ef, ENoEmpty E -> EfReal E ef -> ef [] = None) /\
  (~ RdOnline (fun _ _ => [true]) (fun _ _ => True) (fun _ _ => false) rd_bad eq /\ ~ RdStable rd_exact) /\
  SObsLe (aseq (WrP ESBytesRFC.ser_rfc ESBytesRFC.rwok ESBytesRFC.rcls) (RdP ESBytesRFC.rd_rfc))
         (QR ESBytesRFC.ser_rfc ESBytesRFC.rwok ESBytesRFC.rcls Response.rsp_sim).

Theorem p3_resp_baseline : P3RespBaseline.
Proof.
  split; [intros; apply resp_system; assumption|].
  split; [intros; eapply online_of_ref; eassumption|].
  split; [intros; apply online_of_components; assumption|].
  split; [intros Ctx Rsp B rd xs s Sf; exact (proj1 (rd_account rd Sf xs s))|].
  split; [intros; eapply ef_of_component; eassumption|].
  split; [exact (conj (proj2 ref_needs_real) (proj2 stable_not_necessary))|].
  exact rfc_system.
Qed.
