(** * SK-Q7-E4-A (file SKLifeEx): an answer from what was put down before a
      connection went wrong (T158, T159, T160)

    The caches of [SKMendEx] have the beginning of a response whose stream
    was reset, and the rest from another stream.  Here the connection goes on
    in any way ([mended_life]): what they put down is still put down, and the
    answer is still what the resource is.  [SKStayTwoEx] and [SKStayThreeEx]
    have continuations after which the whole connection is not
    [SKTurn.Backed] any more.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFUri HFServerConn HFClientConn QARead QABound TRTalk TRLink FS23Nine SKReuse SKCacheRun SKCacheLink SKPart SKPartRun SKPartLink SKCut SKCutLink SKTurn SKHistRun SKHistLink SKMendEx SKLife.
From FvHttp Require FSH3Msg SKReuseEx HFCachePolicyUse HFCacheRangeEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Section Conns.
Variables (cc : ccfg) (sc : scfg) (pl : FSH3Msg.policy) (Co : Type) (ver : Co -> version) (scheme : Co -> bytes).
Variables f u : forall c, list (g_ev (sided (std sc) cc sc (ver c))).
Variables (clk : Co -> nat -> nat) (par : Co -> nat -> nat -> Prop) (vn : nat * nat) (x0 x1 : Co * nat).
Local Abbreviation whole := (whole_ cc sc Co ver f u).
Theorem mended_life Sel strict obs By : Mended cc sc pl Co ver scheme f clk par vn x0 x1 Sel strict obs -> Runs_ (std sc) cc sc Co ver whole -> Counts cc sc pl Co ver scheme f par By ->
  Put_ cc sc pl Co ver scheme whole clk par x0 (ex_begin vn) false /\ Put_ cc sc pl Co ver scheme whole clk par x1 (ex_rest vn) true /\
  exists b, (forall z ez, In (z, ez) (exchanges (mend_group vn x0 x1 strict)) -> exists m, Had mend_world By b z ez m) /\ b = B "abcd" /\
    exists z ez m s, In (z, ez) (exchanges (mend_group vn x0 x1 strict)) /\ m <= 17 /\ (11 <= x_sent ez -> By z -> 11 <= m) /\ mend_world m (ask_all vn) = Some s /\ sh_body s = b.
Proof.
  intros (_ & Ba & Ck & Tb & St & Ra & Da & P0 & _ & P1 & R & Gr & Bg & Wh & _) Ru Cb. split; [now apply put_later|]. split; [now apply put_later|].
  destruct (life_at_once cc sc pl Co ver scheme f u clk par Ru Ba mend_world 2027 (fun t => t) Ck Tb (fun _ _ => False) SKReuseEx.rl SKReuseEx.sure HFCacheRangeEx.no_extensions strict _ Sel St (Da _) (fun q t a _ S => False_ind _ (Bool.diff_false_true S)) (fun a b H => H)
    By _ 17 17 _ _ obs _ _ On_fill Cb Ra R (Nat.le_refl _) Gr Bg) as (_ & b & Al & Hw & _ & _ & W & _).
  exists b. split; [intros z ez I; exact (proj1 (proj2 (Al _ _ I)))|]. split; [symmetry; now apply Hw|]. destruct (W (or_introl eq_refl)) as (z & ez & m & I & L & T & s & E & Bo). exists z, ez, m, s. auto 6.
Qed.
End Conns.
