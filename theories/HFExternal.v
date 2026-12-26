(** Interfaces to field-specific URI syntax, service identity checks,
    gzip member framing and externally decoded DEFLATE blocks. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFUri HFOrigin HFField HFAuthority HFCoreCompletion
  HFFieldPolicyMeaning HFRepr HFDeployment.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** A field definition supplies the grammar, including every reference
    position. The literal alternative is for non-reference productions. *)
Inductive part := Text (v : bytes) | Link (r : reference).
Definition render p := match p with Text v => v | Link r => spelling r end.
Definition check p := match p with Text _ => True | Link r => entry_ok r end.
Definition generated (syntax : bytes -> list part -> Prop) name tree value :=
  syntax name tree /\ value = flat_map render tree /\ Forall check tree.
Theorem embedded syntax name tree value r :
  generated syntax name tree value -> In (Link r) tree ->
  ref_clean (spelling r) = true /\
  (u_frag (parse_ref (spelling r)) <> None -> may_fragment r = true).
Proof.
  intros [_ [_ F]] I. rewrite Forall_forall in F.
  destruct (F (Link r) I) as [C [_ G]]. split; auto.
  destruct (may_fragment r); intuition congruence.
Qed.
Theorem exact_slot syntax name before r after v :
  generated syntax name (before ++ Link r :: after) v ->
  v = flat_map render before ++ spelling r ++ flat_map render after /\ entry_ok r.
Proof.
  intros [_ [-> F]]. rewrite flat_map_app. split; [reflexivity|].
  apply Forall_app in F as [_ F]. inversion F. assumption.
Qed.

Section Validation.
Context {Addr Cert Anchor : Type} (W : world Addr Cert).
Variable anchors : list Anchor.
Variable chain : list Anchor -> Cert -> Prop.
Variable names : Cert -> list refid.
Variable idna : bytes -> bytes -> Prop.
Variable verify_dns : bytes -> bytes -> Prop.
Inductive acceptable : refid -> refid -> Prop :=
| Address ip : length ip = 4 \/ length ip = 16 -> acceptable (IpId ip) (IpId ip)
| Name h ascii san : idna h ascii -> verify_dns ascii san -> acceptable (DnsId h) (DnsId san).
Definition service cert ref :=
  anchors <> [] /\ chain anchors cert /\ exists n, In n (names cert) /\ acceptable ref n.
Definition interface := forall cert ref, w_valid W cert ref <-> service cert ref.
Theorem secured c o :
  interface -> Verified W c o ->
  exists cert ref n, ch_cert c = Some cert /\ identity o = Some ref /\
    anchors <> [] /\ chain anchors cert /\ In n (names cert) /\ acceptable ref n.
Proof.
  intros A [cert [C [ref [I V]]]]. apply A in V.
  destruct V as [L [T [n [N M]]]]. exists cert,ref,n. auto 8.
Qed.
Theorem no_dns_for_ip ip h : ~acceptable (IpId ip) (DnsId h).
Proof. inversion 1. Qed.
End Validation.

Definition le16 a b := bnat a + 256 * bnat b.
Definition extra x := exists a b rest, x = a::b::rest /\ length rest = le16 a b.
Definition terminated x := exists s, ~In x00 s /\ x = s ++ [x00].
Definition optional flags bit (layout : bytes -> Prop) (data : bytes) :=
  if Nat.testbit (bnat flags) bit then layout data else data = [].
Definition checksum prefix x :=
  exists lo hi, x = [lo;hi] /\ N.of_nat (le16 lo hi) = N.modulo (crc32 prefix) 65536%N.
Definition header tail :=
  exists flags time xfl os ex name comment crc,
    length time = 4 /\ bnat flags < 32 /\
    optional flags 2 extra ex /\ optional flags 3 terminated name /\
    optional flags 4 terminated comment /\
    let raw := flags :: (time ++ [xfl;os] ++ ex ++ name ++ comment) in
    optional flags 1 (checksum ([x1f;x8b;x08] ++ raw)) crc /\ tail = raw ++ crc.
Theorem reserved_flags flag tail :
  32 <= bnat flag -> ~header (flag :: tail).
Proof.
  intros L (f & t & x & os & e & n & c & crc & _ & B & _ & _ & _ & _ & E).
  cbn in E. injection E as -> _. lia.
Qed.
Example basic t x os :
  length t = 4 -> header (x00 :: (t ++ [x;os])).
Proof.
  intros T. exists x00,t,x,os,[],[],[],[]. split; [exact T|].
  split; [cbn; lia|]. repeat split; cbn; now rewrite app_nil_r.
Qed.
Definition format f blocks :=
  forall d w, gzipFile f d w <-> members header blocks d w.
Theorem receive_gzip C f blocks d w :
  StandardCodings C f -> format f blocks ->
  members header blocks d w -> cd_dec C (B "gzip") w = Some d.
Proof.
  intros S F M. apply (intact _ _ S). apply (gzip_format _ _ S). now apply F.
Qed.
Theorem resource_use deadline limit memory rate burst samples s :
  Forall (bounded deadline limit memory rate burst) samples ->
  In s samples ->
  octets s <= limit (HFDeployment.part s) /\ allocated s <= memory (HFDeployment.part s) /\
  elapsed s <= deadline.
Proof. rewrite Forall_forall. intros F I. specialize (F _ I). unfold bounded in F. tauto. Qed.
