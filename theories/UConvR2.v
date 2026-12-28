(** * SD-II-VI, F292 and F293 (file UConvR2): which response rebuilds
      HCC-X keeps an eye on

    The user's ruling on V-C4: a field the proxy may remake is not a field
    it may change at will.  [UConvR.fwd1r] drops every field of
    [HFProxy.remade_resp] from the comparison; [HFProxy.FwdResp] keeps
    constraints on them.  F292 sorts the six fields (docs/sd-ii-vi.md,
    section 十七); this file states the two kinds that HCC-X checks:

    - [DateOk]: Date (RFC 9110 6.6.1, [HFProxy.fr_date], [fr_date_made]):
      a Date that was valid is kept; otherwise it is kept, removed, or the
      proxy's own;
    - [CLOk]: Content-Length (RFC 9110 8.6, [HFProxy.fr_length]): kept,
      removed, recomputed for the content forwarded, or declared;
    - [AuthOk]: Proxy-Authenticate and Proxy-Authentication-Info (RFC 9110
      11.7.1, 11.7.3, [HFProxy.fr_proxy_auth]): removed, kept, or the
      proxy's own.

    The observation does not say what the proxy generated, so the check
    takes a declaration [decl] of the proxy's own values; with no
    declaration ([nodecl]) only "kept" and "removed" pass.  [fwd1rc d] is
    [fwd1r] together with these checks.

    Regressions (F293):
    - [drop_ok]: RT's response with Proxy-Authentication-Info removed
      converts under [fwd1rc nodecl] (a lawful removal);
    - [date_added]: a Date the proxy added where there was none converts
      when it is the declared one ([date_made]) and not otherwise;
    - [date_changed]: a valid Date rewritten is refused under every
      declaration, while [fwd1r] does not look at Date at all
      ([date_unseen]: its field check holds whatever Date becomes);
    - [len_remade], [len_wrong], [len_bodiless]: Content-Length ([CLOk]);
    - [fwd1rc_r]: [fwd1rc] is [fwd1r] with more checks, so it adds no
      conversion that [fwd1r] lacks. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Spec Response XOne XOneView XTwo UConvR.
From FvHttp Require SFinal RField5 SNField HFProxy RTConv RTSys Conditional Cache Server Grammar H1Ser.
From FvHttp Require Import RHop4.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.

Set Default Goal Selector "!".

Local Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.

Record decl := Decl { d_year : nat; d_date : option bytes; d_auth : bytes -> list bytes; d_len : option bytes }.
Definition nodecl (y : nat) : decl := Decl y None (fun _ => []) None.

Definition DateOk (d : decl) (f g : list field) : Prop :=
  let a := field_values Cache.s_date f in let b := field_values Cache.s_date g in
  (Conditional.date_field (d_year d) Cache.s_date f <> None -> b = a) /\
  (b = a \/ b = [] \/ exists v, d_date d = Some v /\ b = [v]).

Definition AuthOk (d : decl) (f g : list field) : Prop :=
  forall n, In n [Server.s_proxy_auth; HFProxy.s_proxy_auth_info] ->
    field_values n g = [] \/ field_values n g = field_values n f \/ (d_auth d n <> [] /\ field_values n g = d_auth d n).

(** Content-Length (RFC 9110 8.6; [HFProxy.fr_length], [fr_framed]):
    kept, removed, the length of the content forwarded when there is
    content, or the length the proxy declares.  The view has no request
    method, so a HEAD response is not told from an empty one: where the
    forwarded content is empty, a new value needs the declaration. *)
Definition CLOk (d : decl) (f g : list field) (c : bytes) : Prop :=
  let a := field_values Grammar.s_content_length f in let b := field_values Grammar.s_content_length g in
  b = a \/ b = [] \/ (c <> [] /\ b = [H1Ser.dec (length c)]) \/ (exists v, d_len d = Some v /\ b = [v]).

Definition fwd1rc (d : decl) (a b : view1) : Prop :=
  fwd1r a b /\ agree (fun f g => DateOk d f g /\ AuthOk d f g) (vf a) (vf b) /\
  forall f g c, vf a = Some f -> vf b = Some g -> vc b = Some c -> CLOk d f g c.

Theorem fwd1rc_r d a b : fwd1rc d a b -> fwd1r a b.
Proof. intros (F & _ & _). exact F. Qed.

(** ** Regressions *)
Theorem drop_ok y : exists fs b, RTSys.down_of Conditional.s_GET RTConv.tells_login = Some (fs, b) /\
  fwd1rc (nodecl y) (h1rsp RTConv.tells_login) (fnview fs b []) /\ ~ fwd1 (h1rsp RTConv.tells_login) (fnview fs b []).
Proof.
  destruct UConvR.auth_info_r as (fs & b & E & F & N). exists fs, b. split; [exact E|split; [|exact N]].
  split; [exact F|]. vm_compute in E. injection E as <- <-. split.
  - intros f g Ef Eg. vm_compute in Ef, Eg. injection Ef as <-. injection Eg as <-. split.
    + split; [intros _; vm_compute; reflexivity|left; vm_compute; reflexivity].
    + intros n [<-|[<-|[]]]; left; vm_compute; reflexivity.
  - intros f g c Ef Eg Ec. vm_compute in Ef, Eg, Ec. injection Ef as <-. injection Eg as <-. right. left. vm_compute. reflexivity.
Qed.

Definition dated (v : bytes) : list field := [(s2b "Date", v); (s2b "Content-Length", s2b "0")].
Definition undated : list field := [(s2b "Content-Length", s2b "0")].
Definition date2 := s2b "Mon, 07 Nov 1994 08:49:37 GMT".
Definition date_made : decl := Decl 2026 (Some date2) (fun _ => []) None.

Theorem date_added : (DateOk date_made undated (dated date2) /\ AuthOk date_made undated (dated date2)) /\
  ~ DateOk (nodecl 2026) undated (dated date2).
Proof.
  split.
  - split.
    + split; [intros N; vm_compute in N; contradiction|right; right; exists date2; split; reflexivity].
    + intros n [<-|[<-|[]]]; left; vm_compute; reflexivity.
  - intros (_ & [E|[E|(v & E & _)]]); vm_compute in E; discriminate E.
Qed.

(** A valid Date rewritten is refused, whatever the declaration; [fwd1r]
    alone does not see it, because Date is in [remade_resp]. *)
Theorem date_changed d f g : Conditional.date_field (d_year d) Cache.s_date f <> None ->
  field_values Cache.s_date g <> field_values Cache.s_date f -> ~ DateOk d f g.
Proof. intros V N (K & _). exact (N (K V)). Qed.

Theorem date_unseen opts f g : (forall n, n <> Cache.s_date -> e2e_r opts n = true -> SNField.FKeep n f g) ->
  fkept_r opts f g.
Proof.
  intros H n E. destruct (bytes_eqb n Cache.s_date) eqn:Q.
  - apply bytes_eqb_eq in Q. subst n. unfold e2e_r in E. rewrite !andb_true_iff in E. destruct E as (_ & R). vm_compute in R. discriminate R.
  - apply H; [intros X; subst n; rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in Q; discriminate Q|exact E].
Qed.

(** ** Content-Length *)
Definition lenf (v : bytes) : list field := [(s2b "Content-Length", v)].

(** A length recomputed for the content forwarded is accepted. *)
Theorem len_remade : CLOk (nodecl 2026) (lenf (s2b "9")) (lenf (s2b "5")) (s2b "hello").
Proof. right. right. left. split; [discriminate|vm_compute; reflexivity]. Qed.

(** A length that is not the content's, and not declared, is refused. *)
Theorem len_wrong : ~ CLOk (nodecl 2026) (lenf (s2b "5")) (lenf (s2b "7")) (s2b "hello").
Proof. intros [E|[E|[(_ & E)|(v & E & _)]]]; vm_compute in E; discriminate E. Qed.

(** With no content (a HEAD or 304 response), a changed length is refused
    unless declared: a proxy that transforms the representation may give
    the length its transformed GET response would have (RFC 9110 8.6),
    and it is accepted when it declares that length. *)
Theorem len_bodiless : ~ CLOk (nodecl 2026) (lenf (s2b "5")) (lenf (s2b "3")) [] /\
  CLOk (Decl 2026 None (fun _ => []) (Some (s2b "3"))) (lenf (s2b "5")) (lenf (s2b "3")) [].
Proof.
  split; [intros [E|[E|[(N & _)|(v & E & _)]]]; [vm_compute in E; discriminate E|vm_compute in E; discriminate E|exact (N eq_refl)|discriminate E]|].
  right. right. right. exists (s2b "3"). split; reflexivity.
Qed.

