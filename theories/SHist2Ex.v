(** * SD-II-S, second round: the facts are inhabited on HCC v1

    Each fact of [SHist2] holds on a well-formed [HCCv1.Observation]
    (the derivations are not vacuous), and each unit has a targeted
    control: an observation proved consistent on its own, on which the
    fact is shown false directly. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec HFUri RHccI RHop4 RResolve RHop5 RResp5 RCore5 RField5 HCCv1 SHist1 SHist2.
From FvHttp Require Import RHop4Ex RResp5Ex RInteg5 HCCv1Ex SHist1Ex.
From FvHttp Require RHccIEx RHop3 SNTarget SLHist HFOrigin.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

(** The observation of one hop with extra components [xs]; [eu u] is
    [ex u []]. *)
Definition ex (u : @iobs qview) (xs : list cobs) : Observation := RH (lift (Hop4 [] u xs [] [] [] [] [] [] false false [])) [] ([], []).

Lemma wf_ex u xs : XObsWF u xs -> ip u = None -> WF (ex u xs).
Proof.
  intros X P. split; [split; [apply lift_wf|split; [cbn; lia|split]]|apply statwf_bare; [reflexivity|reflexivity|intros k n st s r []]].
  - split; [intros c o ys N; destruct c; discriminate N|split; [exact X|]].
    split; [intros E; discriminate E|split; [intros E; discriminate E|]].
    split; [intros a k []|split; [intros k []|split; [intros a m k n []|]]].
    split; [intros a []|split; [intros k []|split; [intros k n st []|split; [intros y s1 s2 []|intros a []]]]].
  - intros c o ys N. destruct c; discriminate N.
  - split; [split; [split; [intros s a b []|split; [intros s a b []|split; [intros s r []|split; [intros s r []|split; [intros s j r sp v I N []|intros i s r w sp v I Ew N []]]]]]|intros s a r b I []]|].
    split; [intros c o ys N; destruct c; discriminate N|intros sp E; cbn in E; rewrite P in E; discriminate E].
Qed.

Lemma consistent_ex u xs : HCCIx qok u xs -> (forall s, ~ In (s, None) (ig u)) -> Consistent (ex u xs).
Proof.
  intros X Nc. split; [split; [|split; [intros [|c] s a b []|split; [intros s a b []|intros a m k n s s' ra rb []]]]|intros c i k v v' []].
  assert (NC : NoConn (Hop4 [] u xs [] [] [] [] [] [] false false [])) by (split; [intros c o ys s N; destruct c; discriminate N|exact Nc]).
  apply (proj2 (lift_cons qok qok fwd1 _ NC)).
  split; [intros c o ys N; destruct c; discriminate N|split; [exact X|]].
  split; [intros c i k v v' []|split; [intros F; discriminate F|split; [intros a m s s' []|split; [intros a m m' s []|]]]].
  split; [intros a m m' k n k' n' []|split; [intros F; discriminate F|split; [intros a m s []|intros a m k n sp v []]]].
Qed.

(** ** PH-05 and PH-18: the content taken as the next request

    The front-end writes one request [(0, 8)] whose content starts at 4
    (its Content-Length); the reader takes [(0, 4)] and then [(4, 8)]. *)
Definition up05 : @iobs qview := IObs (Some [((0, 8), qa4)]) [((0, 4), qa4); ((4, 8), qa4)] None [] [].

Theorem ph05_inhabited : WF (eu up05) /\ BodyAsNext (eu up05) /\ Viol (eu up05).
Proof.
  assert (W : WF (eu up05)) by (apply wf_eu; [xwf|reflexivity]).
  assert (F : BodyAsNext (eu up05)) by (exists [((0, 8), qa4)], 0, 0, 8, qa4, 4, (4, 8), qa4; split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [lia|split; [cbn; lia|split; [right; left; reflexivity|split; [reflexivity|cbn; lia]]]]]]]).
  exact (conj W (conj F (body_next _ W F))).
Qed.

(** ** PH-19: the downgraded request cut early at 6 *)
Definition up19 : @iobs qview := IObs (Some [((0, 8), qa4)]) [((0, 6), qa4); ((6, 8), qa4)] None [] [].

Theorem ph19_inhabited : WF (eu up19) /\ EarlyCut (eu up19) /\ Viol (eu up19).
Proof.
  assert (W : WF (eu up19)) by (apply wf_eu; [xwf|reflexivity]).
  assert (F : EarlyCut (eu up19)) by (exists [((0, 8), qa4)], 0, 0, 8, qa4, 6, qa4, (6, 8), qa4; split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [lia|split; [right; left; reflexivity|split; [reflexivity|cbn; lia]]]]]]).
  exact (conj W (conj F (early_cut _ W F))).
Qed.

(** ** PH-06 and PH-22: a read over the next request

    The front-end writes [(0, 4)] and [(4, 8)]; the back-end's first read
    runs to 6. *)
Definition up06 : @iobs qview := IObs (Some w2q) [((0, 6), qa4); ((6, 8), qa4)] None [] [].

Theorem ph06_inhabited : WF (eu up06) /\ ReadOver (eu up06) /\ Viol (eu up06).
Proof.
  assert (W : WF (eu up06)) by (apply wf_eu; [xwf|reflexivity]).
  assert (F : ReadOver (eu up06)) by (exists w2q; split; [reflexivity|exists 0, 1; cbn; lia]).
  exact (conj W (conj F (read_over _ W F))).
Qed.

(** ** PH-10: the field lists differ

    The load balancer's view of the request has no Host field, the
    back-end's has one (F-088). *)
Definition up10 : @iobs qview := IObs (Some [((0, 4), q [] 4)]) [((0, 4), q [(B "Host", B "b")] 4)] None [] [].

Theorem ph10_inhabited : WF (eu up10) /\ FieldSplit (eu up10) /\ Viol (eu up10).
Proof.
  assert (W : WF (eu up10)) by (apply wf_eu; [xwf|reflexivity]).
  assert (F : FieldSplit (eu up10)).
  { exists [((0, 4), q [] 4)], 0, (0, 4), (q [] 4), (0, 4), (q [(B "Host", B "b")] 4), [], [(B "Host", B "b")].
    split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
    intros K. specialize (K (B "host")). vm_compute in K. discriminate K. }
  exact (conj W (conj F (field_split _ W F))).
Qed.

(** F190: a closer witness.  Both sides see the ordinary fields; the
    back-end also sees the masked Host the load balancer does not (F-085:
    hidden from the front-end, visible to the back-end). *)
Definition fsv : list field := [(B "Host", B "a"); (B "Accept", B "*/*")].
Definition fsh : list field := [(B "Host", B "a"); (B "Accept", B "*/*"); (B "Host", B "b")].
Definition up10b : @iobs qview := IObs (Some [((0, 4), q fsv 4)]) [((0, 4), q fsh 4)] None [] [].

Theorem ph10b_inhabited : WF (eu up10b) /\ FieldSplit (eu up10b) /\ Viol (eu up10b).
Proof.
  assert (W : WF (eu up10b)) by (apply wf_eu; [xwf|reflexivity]).
  assert (F : FieldSplit (eu up10b)).
  { exists [((0, 4), q fsv 4)], 0, (0, 4), (q fsv 4), (0, 4), (q fsh 4), fsv, fsh.
    split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
    intros K. specialize (K (B "host")). vm_compute in K. discriminate K. }
  exact (conj W (conj F (field_split _ W F))).
Qed.

(** ** PH-03 and PH-07: the firewall's division

    The web server's reads; the writer (the client) is not recorded.  The
    firewall FW-1 takes the same input as one message.  PH-03 (F-149): the
    web server starts a new request inside the firewall's content.  PH-07
    (F-150, F-151): the firewall's one message is the web server's two
    requests. *)
Definition up03 : @iobs qview := IObs None [((0, 3), qa4); ((3, 6), qa4)] None [] [].
Definition fw (d : list span) (duty same : bool) : cobs := CObs d duty same.

Lemma up03_hccix xs : Forall (fun c => Relevant c -> RHcc.Aligned (cdiv c) [(0, 3); (3, 6)]) xs -> HCCIx qok up03 xs.
Proof.
  intros F. exists [((0, 3), qa4, []); ((3, 6), qa4, [])]. split; [RHccIEx.seqt|split; [split; [|split]|split; [split; [|split]|exact F]]].
  - intros w E. discriminate E.
  - intros i N. exfalso. apply N. reflexivity.
  - intros i k s [].
  - intros [|[|[|j]]] sp v N; cbn in N; try discriminate; try (destruct j; discriminate); injection N as <- <-; eexists _, _; (split; [reflexivity|apply qok_refl]).
  - intros sp E. discriminate E.
  - intros [|[|j]]; [reflexivity|reflexivity|destruct j; reflexivity].
Qed.

Lemma xwf03 d duty same : (Relevant (fw d duty same) -> RHccI.Seq d) -> XObsWF up03 [fw d duty same].
Proof. intros S. split; [RHccIEx.obswf|constructor; [exact S|constructor]]. Qed.

Theorem ph03_inhabited : WF (ex up03 [fw [(0, 6)] true true]) /\ ComponentSplit (ex up03 [fw [(0, 6)] true true]) /\ Viol (ex up03 [fw [(0, 6)] true true]).
Proof.
  assert (W : WF (ex up03 [fw [(0, 6)] true true])) by (apply wf_ex; [apply xwf03; intros _; RHccIEx.seqt|reflexivity]).
  assert (F : ComponentSplit (ex up03 [fw [(0, 6)] true true])).
  { exists (fw [(0, 6)] true true). split; [left; reflexivity|split; [split; reflexivity|left]]. exists 1, 0. cbn. lia. }
  exact (conj W (conj F (component_split _ W F))).
Qed.

Definition up07 : @iobs qview := IObs None [((0, 2), qa4); ((2, 4), qa4)] None [] [].

Theorem ph07_inhabited : WF (ex up07 [fw [(0, 4)] true true]) /\ ComponentSplit (ex up07 [fw [(0, 4)] true true]) /\ Viol (ex up07 [fw [(0, 4)] true true]).
Proof.
  assert (W : WF (ex up07 [fw [(0, 4)] true true])).
  { apply wf_ex; [split; [RHccIEx.obswf|constructor; [intros _; RHccIEx.seqt|constructor]]|reflexivity]. }
  assert (F : ComponentSplit (ex up07 [fw [(0, 4)] true true])).
  { exists (fw [(0, 4)] true true). split; [left; reflexivity|split; [split; reflexivity|right]]. exists 0, 0, 1. vm_compute. lia. }
  exact (conj W (conj F (component_split _ W F))).
Qed.

(** Without the relevance marks the fact does not hold: a bystander's
    parse ([cduty] false), or a division of other bytes ([csame] false). *)
Theorem ph03_marks : ~ ComponentSplit (ex up03 [fw [(0, 6)] false true]) /\ ~ ComponentSplit (ex up03 [fw [(0, 6)] true false]).
Proof. split; intros (c & [<-|[]] & (D & S) & _); discriminate. Qed.

(** ** PH-54: the fixed target identity

    NGINX takes the host of the absolute-form target [http://b/x], Varnish
    the Host field [a] (F-224, F-225).  HCC v1's identity ([tview_of], the
    absolute form first, RFC 9112 §3.2.2) gives two identities. *)
Definition tn : tview := tview_of SNTarget.cxh (get (B "http://b/x") (B "a")).
Definition up54 : @iobs qview := IObs (Some [((0, 4), qt' tn)]) [((0, 4), qt' ta)] None [] [].

Theorem ph54_inhabited : WF (eu up54) /\ TargetSplit (eu up54) /\ Viol (eu up54).
Proof.
  assert (W : WF (eu up54)) by (apply wf_eu; [xwf|reflexivity]).
  assert (F : TargetSplit (eu up54)).
  { exists [((0, 4), qt' tn)], 0, (0, 4), (qt' tn), (0, 4), (qt' ta), tn, ta.
    exists ltac:(let x := eval vm_compute in (tid tn) in match x with Some ?i => exact i end).
    exists ltac:(let x := eval vm_compute in (tid ta) in match x with Some ?i => exact i end).
    split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
    split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|vm_compute; discriminate]]. }
  exact (conj W (conj F (ph54 _ W F))).
Qed.

(** The fixed identity accepts an empty host: [http://b@/x] is an
    identifiable target whose host is empty, where RFC 9110 §4.2.1 has the
    recipient reject such a URI as invalid. *)
Theorem empty_host : exists i, tview_of SNTarget.cxh (get (B "http://b@/x") (B "a")) = TV SNTarget.TIdent (Some i) /\
  HFOrigin.o_host (HFOrigin.i_origin i) = [].
Proof. eexists. split; [vm_compute; reflexivity|reflexivity]. Qed.

(** The same for https (RFC 9110 §4.2.2). *)
Theorem empty_host_https : exists i, tview_of SNTarget.cxh (get (B "https://b@/x") (B "a")) = TV SNTarget.TIdent (Some i) /\
  HFOrigin.o_host (HFOrigin.i_origin i) = [].
Proof. eexists. split; [vm_compute; reflexivity|reflexivity]. Qed.

(** ** Targeted controls *)

(** PH-05, PH-18, PH-19: the reader takes the writer's whole request,
    content included. *)
Definition upn : @iobs qview := IObs (Some [((0, 8), qa4)]) [((0, 8), qa4)] None [] [].

Lemma upn_ok : WF (eu upn) /\ Consistent (eu upn).
Proof.
  split; [apply wf_eu; [xwf|reflexivity]|].
  apply consistent_eu; [|intros s []].
  destruct (RHccIEx.safe_by qok upn [((0, 8), qa4)] eq_refl
    ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt) ltac:(RHccIEx.alignt) ltac:(RHccIEx.semt; apply qok_refl)
    ltac:(intros [|i] L; cbn in L; [split; [reflexivity|intros; reflexivity]|lia])) as (_ & _ & S).
  apply hccix_nil. exact S.
Qed.

Theorem c05 : WF (eu upn) /\ Consistent (eu upn) /\ ~ BodyAsNext (eu upn).
Proof.
  split; [exact (proj1 upn_ok)|split; [exact (proj2 upn_ok)|]].
  intros (w & j & a & b & v & n & s' & v' & Ew & Nw & Qv & P & L & I & F & _).
  injection Ew as <-. destruct j as [|j]; [|destruct j; discriminate Nw]. injection Nw as <- <- <-.
  destruct I as [I|[]]. injection I as <- _. injection Qv as <-. cbn in F. lia.
Qed.

Theorem c19 : WF (eu upn) /\ Consistent (eu upn) /\ ~ EarlyCut (eu upn).
Proof.
  split; [exact (proj1 upn_ok)|split; [exact (proj2 upn_ok)|]].
  intros (w & j & a & b & v & b' & v' & s'' & v'' & Ew & Nw & Nr & L & _).
  injection Ew as <-. destruct j as [|j]; [|destruct j; discriminate Nw]. injection Nw as <- <- <-. injection Nr as <- <-. lia.
Qed.

(** PH-06, PH-22: the back-end reads the front-end's requests one by
    one ([HCCv1Ex.n_pipeline]). *)
Theorem c06 : Safe ep /\ ~ ReadOver ep.
Proof.
  split; [exact n_pipeline|]. intros (w & Ew & j & k & Lj & Lk & S). injection Ew as <-.
  change (map fst (ir (up_of ep))) with [(0, 4); (4, 8)] in *. cbn in Lj, Lk.
  destruct j as [|[|j]]; [| |lia]; (destruct k as [|[|k]]; [| |lia]); cbn in S; lia.
Qed.

(** PH-10: the same field list on both sides. *)
Theorem c10 : WF (eu upn) /\ Consistent (eu upn) /\ ~ FieldSplit (eu upn).
Proof.
  split; [exact (proj1 upn_ok)|split; [exact (proj2 upn_ok)|]].
  intros (w & j & sp & v & sp' & v' & f & f' & Ew & Nw & Nr & F & F' & N).
  injection Ew as <-. destruct j as [|j]; [|destruct j; discriminate Nw]. injection Nw as <- <-. injection Nr as <- <-.
  injection F as <-. injection F' as <-. apply N. intros n. unfold SNField.FKeep. destruct (SNField.memb n _); [split; [reflexivity|reflexivity]|reflexivity].
Qed.

(** PH-03, PH-07: the firewall divides the input as the web server does. *)
Theorem c03 : WF (ex up03 [fw [(0, 3); (3, 6)] true true]) /\ Consistent (ex up03 [fw [(0, 3); (3, 6)] true true]) /\
  ~ ComponentSplit (ex up03 [fw [(0, 3); (3, 6)] true true]).
Proof.
  split; [apply wf_ex; [apply xwf03; intros _; RHccIEx.seqt|reflexivity]|split].
  - apply consistent_ex; [|intros s []]. apply up03_hccix. constructor; [intros _; apply RHop3.aligned_self|constructor].
  - intros (c & [<-|[]] & _ & [(j & k & Lj & Lk & _ & I)|(k & j0 & j1 & (L0 & L1) & Lk & I0 & I1)]); cbn in *.
    + destruct j as [|[|j]]; [| |lia]; (destruct k as [|[|k]]; [| |lia]); cbn in I; lia.
    + unfold SLHist.inside in *. destruct j1 as [|[|j1]]; [lia| |lia]. destruct j0 as [|j0]; [|lia].
      destruct k as [|[|k]]; [| |lia]; cbn in I0, I1; lia.
Qed.

(** PH-54: the absolute form [http://a/x] and the Host field [a]: two
    forms, one identity. *)
Definition tabs : tview := tview_of SNTarget.cxh (get (B "http://a/x") (B "a")).
Definition up54n : @iobs qview := IObs (Some [((0, 4), qt' tabs)]) [((0, 4), qt' ta)] None [] [].

Lemma tabs_ta : tabs = ta.
Proof. vm_compute. reflexivity. Qed.

Theorem c54 : WF (eu up54n) /\ Consistent (eu up54n) /\ ~ TargetSplit (eu up54n).
Proof.
  split; [apply wf_eu; [xwf|reflexivity]|split].
  - apply consistent_eu; [|intros s []]. unfold up54n. rewrite tabs_ta.
    destruct (RHccIEx.safe_by qok (IObs (Some [((0, 4), qt' ta)]) [((0, 4), qt' ta)] None [] []) [((0, 4), qt' ta)] eq_refl
      ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt) ltac:(RHccIEx.alignt) ltac:(RHccIEx.semt; apply qok_refl)
      ltac:(intros [|i] L; cbn in L; [split; [reflexivity|intros; reflexivity]|lia])) as (_ & _ & S).
    apply hccix_nil. exact S.
  - intros (w & j & sp & v & sp' & v' & t & t' & x & x' & Ew & Nw & Nr & Tv & Tv' & Ix & Ix' & Nx).
    injection Ew as <-. destruct j as [|j]; [|destruct j; discriminate Nw]. injection Nw as <- <-. injection Nr as <- <-.
    injection Tv as <-. injection Tv' as <-. rewrite tabs_ta in Ix. rewrite Ix in Ix'. injection Ix' as E. exact (Nx E).
Qed.
