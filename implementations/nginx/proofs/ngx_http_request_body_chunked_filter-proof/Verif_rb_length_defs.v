(** * ngx_http_request_body_length_filter: helpers shared by the VST proof files. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel ngx_http_request_body_filters RbDefs RbChainLib RbSpecLength.
Local Open Scope logic.

Section V.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.

Definition lrest1v (rv : rq) (rbv : rbs) : Z := lrest1 (rb_rest rbv) (q_cln rv).

Definition rbat (rbv : rbs) (rest : Z) (f : val) : reptype trb :=
  rb_val (mkrb rest (rb_recv rbv) f (rb_busy rbv) (rb_ch rbv)).

Lemma alloc_ev_true p : p <> nullval -> alloc_ev p = EAlloc true.
Proof. intros. unfold alloc_ev. rewrite if_false by auto. reflexivity. Qed.

Lemma alloc_ev_false : alloc_ev nullval = EAlloc false.
Proof. unfold alloc_ev. rewrite if_true by auto. reflexivity. Qed.

Lemma repeat_snoc {A} (a : A) n : repeat a n ++ [a] = repeat a (S n).
Proof. induction n; simpl; f_equal; auto. Qed.

Lemma hist_snoc h n : 0 <= n -> (h ++ repeat (EAlloc true) (Z.to_nat n)) ++ [EAlloc true] =
  h ++ repeat (EAlloc true) (Z.to_nat (n + 1)).
Proof.
  intros. rewrite <- app_assoc, repeat_snoc. f_equal. f_equal. lia.
Qed.

Lemma lplanr_len rv rbv L gv : Zlength (lplanr rv rbv L gv) <= Zlength L.
Proof. apply lplan_len. Qed.

Lemma lbs_allocs h n : lbs (h ++ repeat (EAlloc true) n) = lbs h.
Proof.
  induction h as [|e h IH]; simpl.
  - induction n; simpl; auto.
  - destruct e; rewrite ?IH; auto.
Qed.

Definition Gprog : funspecs := [memset_spec; get_free_buf_spec ST; update_chains_spec ST PASSED].

(** The loop body from [b = tl->buf] (after a successful allocation) to
    [ll = &tl->next], as in the Clight of the function. *)
Definition len_tail : statement :=
(Ssequence
                        (Sset _b
                          (Efield
                            (Ederef
                              (Etempvar _tl (tptr (Tstruct _ngx_chain_s noattr)))
                              (Tstruct _ngx_chain_s noattr)) _buf
                            (tptr (Tstruct _ngx_buf_s noattr))))
                        (Ssequence
                          (Scall None
                            (Evar _memset (Tfunction
                                            ((tptr tvoid) :: tint ::
                                             tulong :: nil) (tptr tvoid)
                                            cc_default))
                            ((Etempvar _b (tptr (Tstruct _ngx_buf_s noattr))) ::
                             (Econst_int (Int.repr 0) tint) ::
                             (Esizeof (Tstruct _ngx_buf_s noattr) tulong) ::
                             nil))
                          (Ssequence
                            (Sassign
                              (Efield
                                (Ederef
                                  (Etempvar _b (tptr (Tstruct _ngx_buf_s noattr)))
                                  (Tstruct _ngx_buf_s noattr)) _temporary
                                tuint) (Econst_int (Int.repr 1) tint))
                            (Ssequence
                              (Sassign
                                (Efield
                                  (Ederef
                                    (Etempvar _b (tptr (Tstruct _ngx_buf_s noattr)))
                                    (Tstruct _ngx_buf_s noattr)) _tag
                                  (tptr tvoid))
                                (Ecast
                                  (Eaddrof (Evar _ngx_http_rb_tag tschar)
                                    (tptr tschar)) (tptr tvoid)))
                              (Ssequence
                                (Ssequence
                                  (Sset _t'29
                                    (Efield
                                      (Ederef
                                        (Etempvar _cl (tptr (Tstruct _ngx_chain_s noattr)))
                                        (Tstruct _ngx_chain_s noattr)) _buf
                                      (tptr (Tstruct _ngx_buf_s noattr))))
                                  (Ssequence
                                    (Sset _t'30
                                      (Efield
                                        (Ederef
                                          (Etempvar _t'29 (tptr (Tstruct _ngx_buf_s noattr)))
                                          (Tstruct _ngx_buf_s noattr)) _pos
                                        (tptr tuchar)))
                                    (Sassign
                                      (Efield
                                        (Ederef
                                          (Etempvar _b (tptr (Tstruct _ngx_buf_s noattr)))
                                          (Tstruct _ngx_buf_s noattr)) _start
                                        (tptr tuchar))
                                      (Etempvar _t'30 (tptr tuchar)))))
                                (Ssequence
                                  (Ssequence
                                    (Sset _t'27
                                      (Efield
                                        (Ederef
                                          (Etempvar _cl (tptr (Tstruct _ngx_chain_s noattr)))
                                          (Tstruct _ngx_chain_s noattr)) _buf
                                        (tptr (Tstruct _ngx_buf_s noattr))))
                                    (Ssequence
                                      (Sset _t'28
                                        (Efield
                                          (Ederef
                                            (Etempvar _t'27 (tptr (Tstruct _ngx_buf_s noattr)))
                                            (Tstruct _ngx_buf_s noattr)) _pos
                                          (tptr tuchar)))
                                      (Sassign
                                        (Efield
                                          (Ederef
                                            (Etempvar _b (tptr (Tstruct _ngx_buf_s noattr)))
                                            (Tstruct _ngx_buf_s noattr)) _pos
                                          (tptr tuchar))
                                        (Etempvar _t'28 (tptr tuchar)))))
                                  (Ssequence
                                    (Ssequence
                                      (Sset _t'25
                                        (Efield
                                          (Ederef
                                            (Etempvar _cl (tptr (Tstruct _ngx_chain_s noattr)))
                                            (Tstruct _ngx_chain_s noattr))
                                          _buf
                                          (tptr (Tstruct _ngx_buf_s noattr))))
                                      (Ssequence
                                        (Sset _t'26
                                          (Efield
                                            (Ederef
                                              (Etempvar _t'25 (tptr (Tstruct _ngx_buf_s noattr)))
                                              (Tstruct _ngx_buf_s noattr))
                                            _last (tptr tuchar)))
                                        (Sassign
                                          (Efield
                                            (Ederef
                                              (Etempvar _b (tptr (Tstruct _ngx_buf_s noattr)))
                                              (Tstruct _ngx_buf_s noattr))
                                            _last (tptr tuchar))
                                          (Etempvar _t'26 (tptr tuchar)))))
                                    (Ssequence
                                      (Ssequence
                                        (Sset _t'23
                                          (Efield
                                            (Ederef
                                              (Etempvar _cl (tptr (Tstruct _ngx_chain_s noattr)))
                                              (Tstruct _ngx_chain_s noattr))
                                            _buf
                                            (tptr (Tstruct _ngx_buf_s noattr))))
                                        (Ssequence
                                          (Sset _t'24
                                            (Efield
                                              (Ederef
                                                (Etempvar _t'23 (tptr (Tstruct _ngx_buf_s noattr)))
                                                (Tstruct _ngx_buf_s noattr))
                                              _end (tptr tuchar)))
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _b (tptr (Tstruct _ngx_buf_s noattr)))
                                                (Tstruct _ngx_buf_s noattr))
                                              _end (tptr tuchar))
                                            (Etempvar _t'24 (tptr tuchar)))))
                                      (Ssequence
                                        (Ssequence
                                          (Sset _t'22
                                            (Efield
                                              (Ederef
                                                (Etempvar _r (tptr (Tstruct _ngx_http_request_s noattr)))
                                                (Tstruct _ngx_http_request_s noattr))
                                              _request_body_no_buffering
                                              tuint))
                                          (Sassign
                                            (Efield
                                              (Ederef
                                                (Etempvar _b (tptr (Tstruct _ngx_buf_s noattr)))
                                                (Tstruct _ngx_buf_s noattr))
                                              _flush tuint)
                                            (Etempvar _t'22 tuint)))
                                        (Ssequence
                                          (Ssequence
                                            (Sset _t'18
                                              (Efield
                                                (Ederef
                                                  (Etempvar _cl (tptr (Tstruct _ngx_chain_s noattr)))
                                                  (Tstruct _ngx_chain_s noattr))
                                                _buf
                                                (tptr (Tstruct _ngx_buf_s noattr))))
                                            (Ssequence
                                              (Sset _t'19
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _t'18 (tptr (Tstruct _ngx_buf_s noattr)))
                                                    (Tstruct _ngx_buf_s noattr))
                                                  _last (tptr tuchar)))
                                              (Ssequence
                                                (Sset _t'20
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _cl (tptr (Tstruct _ngx_chain_s noattr)))
                                                      (Tstruct _ngx_chain_s noattr))
                                                    _buf
                                                    (tptr (Tstruct _ngx_buf_s noattr))))
                                                (Ssequence
                                                  (Sset _t'21
                                                    (Efield
                                                      (Ederef
                                                        (Etempvar _t'20 (tptr (Tstruct _ngx_buf_s noattr)))
                                                        (Tstruct _ngx_buf_s noattr))
                                                      _pos (tptr tuchar)))
                                                  (Sset _size
                                                    (Ebinop Osub
                                                      (Etempvar _t'19 (tptr tuchar))
                                                      (Etempvar _t'21 (tptr tuchar))
                                                      tlong))))))
                                          (Ssequence
                                            (Ssequence
                                              (Sset _t'7
                                                (Efield
                                                  (Ederef
                                                    (Etempvar _rb (tptr (Tstruct _ngx_http_request_body_s noattr)))
                                                    (Tstruct _ngx_http_request_body_s noattr))
                                                  _rest tlong))
                                              (Sifthenelse (Ebinop Olt
                                                             (Ecast
                                                               (Etempvar _size tulong)
                                                               tlong)
                                                             (Etempvar _t'7 tlong)
                                                             tint)
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'15
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _cl (tptr (Tstruct _ngx_chain_s noattr)))
                                                          (Tstruct _ngx_chain_s noattr))
                                                        _buf
                                                        (tptr (Tstruct _ngx_buf_s noattr))))
                                                    (Ssequence
                                                      (Sset _t'16
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _cl (tptr (Tstruct _ngx_chain_s noattr)))
                                                            (Tstruct _ngx_chain_s noattr))
                                                          _buf
                                                          (tptr (Tstruct _ngx_buf_s noattr))))
                                                      (Ssequence
                                                        (Sset _t'17
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _t'16 (tptr (Tstruct _ngx_buf_s noattr)))
                                                              (Tstruct _ngx_buf_s noattr))
                                                            _last
                                                            (tptr tuchar)))
                                                        (Sassign
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _t'15 (tptr (Tstruct _ngx_buf_s noattr)))
                                                              (Tstruct _ngx_buf_s noattr))
                                                            _pos
                                                            (tptr tuchar))
                                                          (Etempvar _t'17 (tptr tuchar))))))
                                                  (Ssequence
                                                    (Sset _t'14
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _rb (tptr (Tstruct _ngx_http_request_body_s noattr)))
                                                          (Tstruct _ngx_http_request_body_s noattr))
                                                        _rest tlong))
                                                    (Sassign
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _rb (tptr (Tstruct _ngx_http_request_body_s noattr)))
                                                          (Tstruct _ngx_http_request_body_s noattr))
                                                        _rest tlong)
                                                      (Ebinop Osub
                                                        (Etempvar _t'14 tlong)
                                                        (Etempvar _size tulong)
                                                        tulong))))
                                                (Ssequence
                                                  (Ssequence
                                                    (Sset _t'10
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _cl (tptr (Tstruct _ngx_chain_s noattr)))
                                                          (Tstruct _ngx_chain_s noattr))
                                                        _buf
                                                        (tptr (Tstruct _ngx_buf_s noattr))))
                                                    (Ssequence
                                                      (Sset _t'11
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _cl (tptr (Tstruct _ngx_chain_s noattr)))
                                                            (Tstruct _ngx_chain_s noattr))
                                                          _buf
                                                          (tptr (Tstruct _ngx_buf_s noattr))))
                                                      (Ssequence
                                                        (Sset _t'12
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _t'11 (tptr (Tstruct _ngx_buf_s noattr)))
                                                              (Tstruct _ngx_buf_s noattr))
                                                            _pos
                                                            (tptr tuchar)))
                                                        (Ssequence
                                                          (Sset _t'13
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _rb (tptr (Tstruct _ngx_http_request_body_s noattr)))
                                                                (Tstruct _ngx_http_request_body_s noattr))
                                                              _rest tlong))
                                                          (Sassign
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _t'10 (tptr (Tstruct _ngx_buf_s noattr)))
                                                                (Tstruct _ngx_buf_s noattr))
                                                              _pos
                                                              (tptr tuchar))
                                                            (Ebinop Oadd
                                                              (Etempvar _t'12 (tptr tuchar))
                                                              (Ecast
                                                                (Etempvar _t'13 tlong)
                                                                tulong)
                                                              (tptr tuchar)))))))
                                                  (Ssequence
                                                    (Sassign
                                                      (Efield
                                                        (Ederef
                                                          (Etempvar _rb (tptr (Tstruct _ngx_http_request_body_s noattr)))
                                                          (Tstruct _ngx_http_request_body_s noattr))
                                                        _rest tlong)
                                                      (Econst_int (Int.repr 0) tint))
                                                    (Ssequence
                                                      (Ssequence
                                                        (Sset _t'8
                                                          (Efield
                                                            (Ederef
                                                              (Etempvar _cl (tptr (Tstruct _ngx_chain_s noattr)))
                                                              (Tstruct _ngx_chain_s noattr))
                                                            _buf
                                                            (tptr (Tstruct _ngx_buf_s noattr))))
                                                        (Ssequence
                                                          (Sset _t'9
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _t'8 (tptr (Tstruct _ngx_buf_s noattr)))
                                                                (Tstruct _ngx_buf_s noattr))
                                                              _pos
                                                              (tptr tuchar)))
                                                          (Sassign
                                                            (Efield
                                                              (Ederef
                                                                (Etempvar _b (tptr (Tstruct _ngx_buf_s noattr)))
                                                                (Tstruct _ngx_buf_s noattr))
                                                              _last
                                                              (tptr tuchar))
                                                            (Etempvar _t'9 (tptr tuchar)))))
                                                      (Sassign
                                                        (Efield
                                                          (Ederef
                                                            (Etempvar _b (tptr (Tstruct _ngx_buf_s noattr)))
                                                            (Tstruct _ngx_buf_s noattr))
                                                          _last_buf tuint)
                                                        (Econst_int (Int.repr 1) tint)))))))
                                            (Ssequence
                                              (Sassign
                                                (Ederef
                                                  (Etempvar _ll (tptr (tptr (Tstruct _ngx_chain_s noattr))))
                                                  (tptr (Tstruct _ngx_chain_s noattr)))
                                                (Etempvar _tl (tptr (Tstruct _ngx_chain_s noattr))))
                                              (Sset _ll
                                                (Eaddrof
                                                  (Efield
                                                    (Ederef
                                                      (Etempvar _tl (tptr (Tstruct _ngx_chain_s noattr)))
                                                      (Tstruct _ngx_chain_s noattr))
                                                    _next
                                                    (tptr (Tstruct _ngx_chain_s noattr)))
                                                  (tptr (tptr (Tstruct _ngx_chain_s noattr))))))))))))))))).

End V.
