(** * HSD-III-B part 2, B14: a response that ends with its header section reads the same for a HEAD

    Where the server framed its answer for a method that is not HEAD and
    the client's request is a HEAD, H₁ asks that the response has no
    content and that its text ends with its header section.  Then the text
    is also, octet for octet, a response to a HEAD ([wire_as_head]): the
    two ends take the same octets for it.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole RSer HFOctets HFDuplex TRStandard.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Lemma line_nil b p : forall c x1, line b p [] <> LOk c x1.
Proof. intros c x1 E. vm_compute in E. discriminate E. Qed.
Lemma chunked_nil p body tr x' : ~ Chunked p [] body tr x'.
Proof. intros C. inversion C; subst; match goal with X : line _ _ [] = LOk _ _ |- _ => exact (line_nil _ _ _ _ X) end. Qed.
Lemma body_nil_tr p minor fs body tr x' f : Body p minor fs [] body tr x' f -> tr = [].
Proof. intros B. inversion B; subst; [destruct (chunked_nil _ _ _ _ ltac:(eassumption))|reflexivity|reflexivity]. Qed.

Theorem wire_as_head m u r : rsp_status r <> 101 -> (exists k, RspOctets rstrict m u r k) \/ ByClose rstrict m u r ->
  RHead rstrict u (rsp_version r) (rsp_status r) (rsp_reason r) (rsp_fields r) [] -> rsp_body r = [] ->
  exists k, RspOctets rstrict s_HEAD u r k.
Proof.
  intros N101 Srv Wh Eb.
  assert (Shape : exists minor, rsp_version r = (1, minor) /\ rsp_trailers r = []).
  { destruct Srv as [(k & U)|(minor & st & rs & fs & h & _ & _ & _ & E & _)].
    - pose proof (proj2 (U false) []) as R. rewrite app_nil_r in R. destruct r as [ver st rs fs body tr]. cbn [rsp_version rsp_status rsp_reason rsp_fields rsp_body rsp_trailers] in *. subst body.
      inversion R as [x maj minor st' rs' fs' x1 body' tr' x' c0 c H M Bd C]; subst.
      destruct (head_twice _ _ _ _ _ _ _ _ _ _ _ _ _ (rprofile_le_lenient _) (rprofile_le_lenient _) H Wh) as [_ ->].
      exists minor. split; [reflexivity|]. inversion Bd; subst; try reflexivity. exact (body_nil_tr _ _ _ _ _ _ _ ltac:(eassumption)).
    - exists minor. rewrite E. cbn. split; reflexivity. }
  destruct Shape as (minor & Ev & Et). destruct r as [ver st rs fs body tr]. cbn [rsp_version rsp_status rsp_reason rsp_fields rsp_body rsp_trailers] in *. subst ver body tr.
  destruct (rhead_cut _ _ _ _ _ _ _ Wh) as (v & Ev & Nv & Hv). rewrite app_nil_r in Ev. subst v.
  exists (conn_exec CKeep minor fs). intros eof. split; [exact Nv|]. intros z.
  apply (Rs_intro rstrict eof s_HEAD (u ++ z) 1 minor st rs fs z [] [] z CKeep); [exact (Hv z)|reflexivity| |apply conn_exec_ok].
  apply RB_nobody; [unfold tunnel; cbn; apply Nat.eqb_neq in N101; rewrite N101; reflexivity|reflexivity].
Qed.
