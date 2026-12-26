(** Executable checks of the new entry point and data encapsulation. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Conditional Response Exec H1Ser FwdSer HFContext HFUri
  HFH1Detail HFH1DetailEnvelope HFH1DetailTransport HFH1DetailTransfer HFH1DetailMime.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.

Definition q := mkRequest s_GET (B "/") (1,1) [(s_host,B "a")] [] [].
Definition first := B "GET / HTTP/1.1".
Definition header := B "host:a" ++ [CR;LF].
Definition packet := Item RequestMessage (1,1) (ser q).
Definition params := Parameters None None.

Example parsed_request : FramedRequest strict (ser q) q [] false.
Proof. apply (core_sound _ (S (length (ser q)))). vm_compute. reflexivity. Qed.
Lemma self_delimited : RequestOctets strict (ser q) q false.
Proof.
  destruct (proj1 (request_octets _ _ _ _ _) parsed_request) as (x & E & O).
  rewrite app_nil_r in E. rewrite E. exact O.
Qed.
Lemma complete_item final : delimited strict rstrict s_GET final packet.
Proof. exists q,false. split; [apply self_delimited|auto]. Qed.
Example pipeline :
  application_http strict rstrict params [s_GET;s_GET] [packet;packet] (ser q ++ ser q).
Proof.
  exists packet,[packet]. split; [reflexivity|]. split.
  - split; intros v E; discriminate.
  - split; [repeat constructor|]. split.
    + split; [apply complete_item|]. split; [apply complete_item|exact I].
    + cbn [packet octets map concat]. now rewrite app_nil_r.
Qed.

Lemma request_line : start RequestMessage (1,1) first.
Proof.
  apply (Ask s_GET (B "/") s_HTTP11); apply matchb_spec; reflexivity.
Qed.
Lemma host_field : line_of (s_host,B "a") header.
Proof. exists (B "a"). split; [apply matchb_spec; reflexivity|].
  split; [apply matchb_spec; reflexivity|]. split; reflexivity. Qed.
Example one_message mime :
  mime Binary (ser q) -> message_http strict rstrict params s_GET mime Binary (ser q).
Proof.
  intros M. exists packet. split; [split; intros x E; discriminate|].
  split; [assumption|]. split; [|apply complete_item].
  exists (ser q). split.
  2: { exists (ser q),[],[],HFOctets.KEmpty. split.
       - exists (B "/"),(1,1),[(s_host,B "a")]. split; [|reflexivity].
         pose proof parsed_request as P. inversion P; subst.
         match goal with H : Body _ _ _ _ _ _ _ _ |- _ =>
           inversion H; subst; try (vm_compute in *; contradiction); assumption end.
       - rewrite app_nil_r. repeat split. }
  exists first,[(header,header)],[].
  split; [apply request_line|]. split; [|split; reflexivity].
  constructor; [|constructor]. exists (s_host,B "a").
  exists (B "a"),(B "a"). split.
  - constructor. unfold HFH1CoverageSyntax.Clean. cbn. intuition discriminate.
  - split; [reflexivity|]. split; [reflexivity|apply host_field].
Qed.

Example separate_body_rule p fs :
  field_values s_transfer_encoding fs = [] -> field_values s_content_length fs = [] ->
  forall minor x, Body p minor fs x [] [] x false.
Proof. intros. now constructor. Qed.

Example empty_chunked d rest :
  dechunk strict d [(s_transfer_encoding,s_chunked)] (chunk_enc hex [] [] ++ rest)
    (Result [] [] 0 [] []) rest.
Proof.
  apply (roundtrip d [(s_transfer_encoding,s_chunked)] [] s_chunked [] [] rest);
    reflexivity.
Qed.
Example both_directions s :
  duplex [[x61];[x62]] [[x61;x62]] [s] [s] true true.
Proof.
  split; exists []; split; auto. now rewrite app_nil_r.
Qed.
