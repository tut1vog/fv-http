(** RFC 9112 §§6-8. Framing decisions here are at the corresponding
    precedence step of §6.3, after earlier steps have been ruled out. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFContext HFOctets HFGiven HFSend HFDecode.
Import ListNotations.

Lemma switch_ignores m st fs p data body tr rest :
  tunnel m st = true ->
  ReadsAs p (rsp_kind m st fs) fs data body tr rest ->
  body = [] /\ tr = [] /\ rest = data.
Proof. unfold rsp_kind. intros H. rewrite H. auto. Qed.
Lemma te_first fs other none : field_values s_transfer_encoding fs <> [] ->
  coded_kind fs other none = if bytes_eqb (last_coding fs) s_chunked then KChunks else other.
Proof. unfold coded_kind. destruct (field_values s_transfer_encoding fs); congruence. Qed.
Lemma req_last lv knows ahead fs :
  ReqFraming lv knows ahead fs -> field_values s_transfer_encoding fs <> [] ->
  last_coding fs = s_chunked /\ once fs /\ knows = true.
Proof. intros [F P L O _] H. auto. Qed.
Lemma rsp_last fs : field_values s_transfer_encoding fs <> [] ->
  coded_kind fs KClosing KClosing = KChunks \/ coded_kind fs KClosing KClosing = KClosing.
Proof. intros P. rewrite te_first by auto. destruct (bytes_eqb _ _); auto. Qed.
Definition MetadataCoding (hypothetical : list bytes) (fs : list field) :=
  field_values s_transfer_encoding fs = [] \/ codings fs = hypothetical.
Definition UnknownCoding (lv : level) (st : nat) := lv = Should -> st = 501.
Definition NeedLength (hasBody : bool) (fs : list field) :=
  hasBody = true /\ field_values s_content_length fs = [].
Definition Faulty10 (faulty closed : bool) := faulty = true /\ closed = true.
Definition MixedRequest (refused closed : bool) (fs : list field) (used : kind) :=
  closed = true /\ (refused = true \/ used = coded_kind fs KFault KEmpty).

(** The supplied codec relates parameters included in the full
    Transfer-Encoding entries, in order, to content and wire bytes.
    Transfer coding changes leave content unchanged. *)
Definition Entries (fs : list field) := list_elems (field_values s_transfer_encoding fs).
Definition Codec := list bytes -> bytes -> bytes -> Prop.
Definition Recode (codec : Codec) (fs gs : list field) (x y : bytes) :=
  exists c, codec (Entries fs) c x /\ codec (Entries gs) c y.
Definition DropLength (fs : list field) :=
  filter (fun f => negb (bytes_eqb (lower (fst f)) s_content_length)) fs.
Lemma dropped fs : field_values s_content_length (DropLength fs) = [].
Proof.
  unfold field_values, DropLength. induction fs as [|f fs IH]; [reflexivity|].
  cbn [filter]. destruct (bytes_eqb (lower (fst f)) s_content_length) eqn:E.
  - exact IH.
  - cbn [negb filter]. rewrite E. exact IH.
Qed.
Definition MixedForward (codec : Codec) (fs intermediate gs : list field) (x y : bytes) :=
  intermediate = DropLength fs /\ Recode codec intermediate gs x y.
Lemma discarded_before_recode codec fs intermediate gs x y :
  MixedForward codec fs intermediate gs x y ->
  field_values s_content_length intermediate = [].
Proof. intros [-> _]. apply dropped. Qed.

Inductive endpoint := ServerIn | GatewayIn | UserIn.
Inductive action := Reply (n : nat) | ClosePeer | DropResponse | MarkIncomplete.
Definition Unrecoverable (fs : list field) :=
  field_values s_transfer_encoding fs = [] /\ field_values s_content_length fs <> [] /\
  ~ exists n, Announces fs n.
Definition Fatal (who : endpoint) :=
  match who with
  | ServerIn => [Reply 400; ClosePeer]
  | GatewayIn => [ClosePeer; DropResponse; Reply 502]
  | UserIn => [ClosePeer; DropResponse]
  end.
Definition LengthError (fs : list field) (who : endpoint) (steps : list action) :=
  Unrecoverable fs /\ steps = Fatal who.
Lemma fatal_closed fs who steps :
  LengthError fs who steps -> In ClosePeer steps.
Proof. intros [_ ->]. destruct who; simpl; auto. Qed.
Lemma equal_list_never_fatal fs who steps n :
  Announces fs n -> ~ LengthError fs who steps.
Proof. intros H [[_ [_ N]] _]. apply N. eauto. Qed.
Definition BadRequestCoding (fs : list field) (steps : list action) :=
  coded_kind fs KFault KEmpty = KFault /\ steps = Fatal ServerIn.
Definition ShortEnd (expected received : nat) (steps : list action) :=
  received < expected -> In MarkIncomplete steps /\ In ClosePeer steps.
Definition IncompleteRequest (answer : option nat) :=
  match answer with None => True | Some n => 400 <= n < 600 end.
Inductive remaining := DropRest | CheckPrior | Separate | CacheNew | RelayNew.
Definition AfterLast (act : remaining) := act = DropRest \/ act = CheckPrior.
Lemma no_extra act : AfterLast act -> act <> Separate /\ act <> CacheNew /\ act <> RelayNew.
Proof. unfold AfterLast. intuition congruence. Qed.

(** Bounded conversion without wraparound. The arithmetic is in nat.
    At None a local resource limit was exceeded. *)
Definition checked (limit : nat) (digits : bytes) :=
  if hex_value digits <=? limit then Some (hex_value digits) else None.
Lemma exact_size l ds n :
  checked l ds = Some n <-> n = hex_value ds /\ n <= l.
Proof.
  unfold checked. destruct (hex_value ds <=? l) eqn:E.
  - apply Nat.leb_le in E. split; [intros H; inversion H; auto|intros [-> _]; auto].
  - apply Nat.leb_gt in E. split; [discriminate|intros [-> H]; lia].
Qed.
Example refuse_overflow : checked 255 [x31;x30;x30] = None.
Proof. reflexivity. Qed.
Lemma extension_ignored x rest hs ext body tail more :
  line false true x = LOk (hs ++ ext) rest ->
  matches chunk_size hs -> matches chunk_ext ext ->
  0 < hex_value hs -> length body = hex_value hs ->
  rest = body ++ CR :: LF :: tail -> Decodes tail more -> Decodes x (body ++ more).
Proof. intros. eapply DC_chunk; eauto. Qed.
Definition ParameterError (lv : level) (parametersPresent treatedAsError : bool) :=
  lv = Should -> parametersPresent = true -> treatedAsError = true.

(** Registration data. Transformations compare by their input/output
    relation, independently of implementation or encoder choices. *)
Record registration := {
  coding : bytes; description : bytes; specification : bytes;
  parameters : list bytes; transformation : bytes -> bytes -> Prop
}.
Definition ContentRegistry := bytes -> bytes -> bytes -> Prop.
Record Register (lv : level) (known : bytes -> Prop) (content : ContentRegistry)
    (reviewed transferPurpose : bool) (r : registration) : Prop := {
  required : coding r <> [] /\ description r <> [] /\ specification r <> [];
  compatible : known (lower (coding r)) -> forall x y,
    transformation r x y <-> content (lower (coding r)) x y;
  avoid_rank : lv = Should -> ~ In [x71] (map lower (parameters r));
  review : reviewed = true /\ transferPurpose = true
}.
Lemma capital_q known content ok purpose r :
  Register Should known content ok purpose r -> ~ In [x51] (parameters r).
Proof.
  intros [_ _ Q _] H. apply (Q eq_refl).
  exact (in_map lower (parameters r) [x51] H).
Qed.

Inductive LengthOption (body : bool) (fs : list field) : option nat -> Prop :=
| NoLengthRefusal : LengthOption body fs None
| RefuseWithoutLength : NeedLength body fs -> LengthOption body fs (Some 411).
Inductive EndRequest : list action -> Prop :=
| NoReply : EndRequest [ClosePeer]
| IncompleteReply n : IncompleteRequest (Some n) -> EndRequest [Reply n;ClosePeer].
Lemma not_411_with_length body fs : field_values s_content_length fs <> [] ->
  ~ LengthOption body fs (Some 411).
Proof. intros N H. inversion H; subst. unfold NeedLength in *. intuition. Qed.
