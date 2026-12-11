(** Extraction of the executable layer to OCaml (test harness only). *)
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlChar ExtrOcamlNatInt.
From FvHttp Require Import Spec Exec.

Extract Inlined Constant Byte.to_nat => "Char.code".
Extract Inlined Constant Byte.of_nat => "(fun n -> if n < 256 then Some (Char.chr n) else None)".
Extraction Language OCaml.
Set Warnings "-extraction-default-directory".
Extraction "Http_spec.ml" spec strict lenient mkProfile.
