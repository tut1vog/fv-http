(** RFC 9110 §§6.4.2, 7.3, 8.4.1 and 8.8.2.2. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFRepr.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** The URI comparison is after resolution of Content-Location.
    The verifier is independent of the message that makes the claim. *)
Inductive location := Unspecified | SameUri | Different (ref : bytes).
Inductive meaning :=
| NoContent | TargetRepresentation | PossiblyModified | Parts
| Asserted (ref : bytes) (verified : bool) | Unidentified.
Definition RequestMeaning (verify : bytes -> bool) (ref : option bytes) :=
  match ref with None => Unidentified | Some u => Asserted u (verify u) end.
Definition ResponseMeaning (head get : bool) (status : nat) (loc : location)
    (verify : bytes -> bool) :=
  if head || (status =? 204) || (status =? 304) then NoContent
  else if get && (status =? 200) then TargetRepresentation
  else if get && (status =? 203) then PossiblyModified
  else if get && (status =? 206) then Parts
  else match loc with
       | Unspecified => Unidentified
       | SameUri => TargetRepresentation
       | Different u => Asserted u (verify u)
       end.
Lemma head_first get status loc verify :
  ResponseMeaning true get status loc verify = NoContent.
Proof. reflexivity. Qed.
Lemma partial_first loc verify :
  ResponseMeaning false true 206 loc verify = Parts.
Proof. reflexivity. Qed.
Lemma no_implicit_trust u :
  ResponseMeaning false false 200 (Different u) (fun _ => false) = Asserted u false.
Proof. reflexivity. Qed.

(** §7.3 describes customary routes. The choices of cache and proxy
    are policy inputs and not a required lookup order. *)
Inductive route := LocalCache | ViaProxy (proxy : bytes) | ToOrigin | SchemeHandler.
Inductive Routing (hit : bool) (configured : bytes -> Prop) (usable : bool)
                  (sameTarget : route -> Prop) : route -> Prop :=
| Hit : hit = true -> Routing hit configured usable sameTarget LocalCache
| Relay p : configured p -> sameTarget (ViaProxy p) ->
            Routing hit configured usable sameTarget (ViaProxy p)
| Direct : usable = true -> sameTarget ToOrigin ->
           Routing hit configured usable sameTarget ToOrigin
| OtherScheme : sameTarget SchemeHandler -> Routing hit configured usable sameTarget SchemeHandler.
Lemma proxy_target h c u same p :
  Routing h c u same (ViaProxy p) -> c p /\ same (ViaProxy p).
Proof. inversion 1; subst; auto. Qed.

(** External format relations. Deflate here is a zlib wrapper around a
    DEFLATE stream. The bare compressed stream is a distinct object. *)
Record Formats := {
  lzwUnix : bytes -> bytes -> Prop;
  deflateStream : bytes -> bytes -> Prop;
  zlibEnvelope : bytes -> bytes -> bytes -> Prop;
  gzipFile : bytes -> bytes -> Prop
}.
Record StandardCodings (C : coders) (f : Formats) : Prop := {
  unix_compress : forall d e, cd_enc C (B "compress") d e <-> lzwUnix f d e;
  zlib_deflate : forall d e, cd_enc C (B "deflate") d e <->
     exists stream, deflateStream f d stream /\ zlibEnvelope f d stream e;
  gzip_format : forall d e, cd_enc C (B "gzip") d e <-> gzipFile f d e;
  intact : lossless C
}.
Lemma deflate_roundtrip C f d s e :
  StandardCodings C f -> deflateStream f d s -> zlibEnvelope f d s e ->
  cd_dec C (B "deflate") e = Some d.
Proof. intros [_ Z _ L] D E. apply L. apply Z. eauto. Qed.

Inductive comparison := AtOrigin | ConditionalClient | IntermediateCache.
Definition DeducedStrong (who : comparison) (current noDoubleChange hasEntry : bool)
    (date : option nat) (modified : nat) (sameClock sufficientGap : bool) :=
  match who with
  | AtOrigin => current = true /\ noDoubleChange = true
  | _ => hasEntry = true /\ exists t, date = Some t /\ modified + 1 <= t /\
          (sameClock = true \/ sufficientGap = true)
  end.
Lemma clock_uncertain t m :
  ~ DeducedStrong IntermediateCache false false true (Some t) m false false.
Proof. intros [_ [n [_ [_ H]]]]. intuition discriminate. Qed.
Lemma same_second_weak t same gap :
  ~ DeducedStrong ConditionalClient false false true (Some t) t same gap.
Proof. intros [_ [n [N [L _]]]]. inversion N. lia. Qed.
