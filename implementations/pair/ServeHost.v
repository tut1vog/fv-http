(** * DELTA-O94-A (file ServeHost): the joint executions there are, as a user of
      the server's interface

    [DMCommon.Service.Hosted] is what a system has to show to use a server as a
    part of its own.  [ChunkWorld.phist_any], the executions of D2-A to D2-C1
    (any clients, one nginx with its pool, and origins), is one: what is
    brought to an origin on a connection is what nginx wrote there.  So the
    condition is one that a proxy with a pool can meet, and what
    [DMCommon.Service] proves of one connection of a server holds in these
    executions.

    The origin there is [NgxChunk.nginx_body] and not the one that serves
    files: no new deployment is made here.

    - [any_hosts]; [any_serves]: each execution is one of the origins alone.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From DMCommon Require Import Facts Compose Service.
From DMCommon Require Hist.
From DMNginx Require NgxChunk.
From IVPair Require Import ClientRun PoolView PoolWorld PoolChunk ChunkWorld.
Import ListNotations.
Local Open Scope list_scope.
Set Default Goal Selector "!".

Section WORLD.
Variables (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation con w c := (nth_error (m_cs (w_px w)) c).
Definition brought (w : world) (c : nat) : bytes := match con w c with Some u => X.u_wire u | None => [] end.
Definition any_view (w : world) : svc (NB.nginx_body cd2) nat := @Svc (NB.nginx_body cd2) nat (brought w) (w_or w).
Theorem any_hosts : Hosted (NB.nginx_body cd2) nat any_view pstart_any (pstep_any cd1 cd2 hostv).
Proof.
  split; [intros w (_ & E) c; exact (E c)|]. intros w w' S. destruct S as [ev cl _|k p' S _ _ _|c u o' E S (r & (z & Q) & C)].
  - apply SvBring; intros c; [apply starts_refl|reflexivity].
  - apply SvBring; intros c; [|reflexivity]. pose proof (con_goes_c cd1 hostv w k p' c S) as G. unfold any_view, brought. cbn [v_in w_px after m_cs]. destruct (con w c) as [u|]; [|eexists; reflexivity].
    destruct G as (u' & -> & On). exact (XF.uo_wire _ _ On).
  - apply (SvMove _ _ _ _ c); cbn [any_view v_in v_or w_or]; rewrite ?put_at.
    + exact S.
    + unfold brought. rewrite E, Q. destruct C as ((y & Cy) & L). split; [exists (y ++ D.octz z); unfold D.octz in *; rewrite map_app, Cy; symmetry; apply app_assoc|rewrite length_app; lia].
    + reflexivity.
    + intros d. destruct (Nat.eq_dec d c) as [N|N]; [auto|right; now apply put_off].
Qed.
Theorem any_serves h M : phist_any cd1 cd2 hostv h M -> svc_hist (NB.nginx_body cd2) nat (fun n => any_view (h n)) M.
Proof. exact (host_hist _ _ _ _ _ _ _ _ any_hosts). Qed.
End WORLD.
