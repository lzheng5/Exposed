From Coq Require Import ZArith.ZArith Sets.Ensembles Lists.List.
From compcert.lib Require Export Maps.
From CertiCoq.LambdaANF Require Import Ensembles_util map_util set_util List_util tactics.
From CertiCoq.Libraries Require Import maps_util.
Import ListNotations.
Require Import Lia.
From Hammer Require Import Hammer Tactics Reflect.

From Common Require Import Util.
From SemAnnotate Require Import LabeledANF CFABase kCFA WebAssignANF.
From LambdaWeb Require Import Base.

Module An := kCFA.

(* Web Assignment, Parameterized by a Web Strategy *)

(* Sound web assignment guarantees the exposed constraints in LambdaWeb.
   The proof is a functor (`WebAssign`) over a strategy (`WEB_STRATEGY`) that
   says how internal webs are chosen and which exposed web each kind of label
   gets; see the instances at the end of the file. *)

(* Exposed Labels *)
(* `aexposed A` over-approximates the labels that LambdaWeb forces to be exposed:
   - the unknown sides, and everything that escapes to the context;
   - closed under interactions in both directions, since an introduction and
     its elimination must share a web;
   - closed under flow through exposed closures, since the arguments and the
     results of an exposed closure must be exposed;
   - closed under flow through exposed constructors, since the fields of an
     exposed constructor must be exposed. *)
Inductive aexposed (A : An.analysis_result) : labels :=
| AExp_top_intro :
  aexposed A l_top_intro

| AExp_top_elim :
  aexposed A l_top_elim

| AExp_esc :
  forall av,
    (av \in An.ai_esc A) ->
    aexposed A (An.label_of av)

| AExp_int_l :
  forall l1 l2,
    ((l1, l2) \in An.ai_int A) ->
    aexposed A l1 ->
    aexposed A l2

| AExp_int_r :
  forall l1 l2,
    ((l1, l2) \in An.ai_int A) ->
    aexposed A l2 ->
    aexposed A l1

| AExp_param :
  forall l f xs e x av δ β,
    (δ \in An.ai_ctx A l) ->
    (An.AVfun l f β xs e \in An.ai_env A (f, δ)) ->
    aexposed A l ->
    List.In x xs ->
    (av \in An.aeval A (An.abenv_set_list xs δ (M.set f δ β)) x) ->
    aexposed A (An.label_of av)

| AExp_ret :
  forall l av δ,
    aexposed A l ->
    (δ \in An.ai_ctx A l) ->
    (av \in An.ai_ret A (l, δ)) ->
    aexposed A (An.label_of av)

| AExp_fld :
  forall l av,
    aexposed A l ->
    (av \in An.ai_fld A l) ->
    aexposed A (An.label_of av).

Hint Constructors aexposed : core.

(* Exposed webs are consistent with `aexposed` *)
Definition web_map_exposed (W : web_map) (A : An.analysis_result) : Prop :=
  forall l w,
    M.get l W = Some w ->
    (w \in Exposed <-> l \in aexposed A).

(* every label in `avs` is exposed *)
Definition aexposed_avals A avs := forall av, (av \in avs) -> (An.label_of av \in aexposed A).

(* TODO: refactor *)
(* --------------------------------------------------------------- *)
(* Web Strategies                                                  *)
(* --------------------------------------------------------------- *)

(* A web strategy fixes
   - which internal webs a valid web map may use (`web_map_internal`): all the
     proof needs is that the two internal ends of a predicted interaction
     share a web;
   - which exposed web each kind of label gets: closures and call sites by
     arity, constructors and their eliminations all alike.  Exposed webs must
     be agreed on by separately compiled units, so they may only depend on
     what both ends of an interaction know. *)
Module Type WEB_STRATEGY.

  (* internal web assignment constraints *)
  Parameter web_map_internal : web_map -> An.analysis_result -> Prop.

  (* the internal ends of a predicted interaction share a web *)
  Parameter web_map_internal_interact_eq :
    forall W A l1 l2 w1 w2,
      web_map_internal W A ->
      web_map_exposed W A ->
      ((l1, l2) \in An.ai_int A) ->
      W ! l1 = Some w1 ->
      W ! l2 = Some w2 ->
      ~ (w1 \in Exposed) ->
      w1 = w2.

  (* units that do not exist have no labels *)
  Parameter web_map_internal_empty : forall A, web_map_internal (M.empty web) A.

  (* the exposed web of closures and call sites of the given arity *)
  Parameter w_fun_ext : nat -> web.

  (* the exposed web of constructors and their eliminations *)
  Parameter w_con_ext : web.

End WEB_STRATEGY.

Module WebAssign (S : WEB_STRATEGY).

Import S.


(* *Static* Web Map Invariants *)
Definition valid_web_map_context (ω : web_map_context) (θ : An.analysis_context) : Prop :=
  forall (c : color), web_map_internal (ω c) (θ c) /\ web_map_exposed (ω c) (θ c).

(* If the label `l` is exposed in `W`, its web is `wk`. *)
Definition exposed_as (W : web_map) (l : label) (wk : web) : Prop :=
  forall w, W ! l = Some w -> (w \in Exposed) -> w = wk.

(* The two ends of an interaction that actually happens share a web, provided
   both ends have the same exposed web `wk` whenever they are exposed:
   - internal ends: by the strategy;
   - exposed ends: both are `wk`.
   The interaction is predicted by the eliminating unit `c`, and, if the
   introduction is foreign, also by its own unit `c'`. *)
Lemma web_map_edge_eq {θ ω c c' l l' w w' I} (wk : web) :
  valid_web_map_context ω θ ->
  approx_int c (An.ai_int (θ c)) I ->
  (((c', l'), (c, l)) \in I) ->
  (c' <> c -> (l', l_top_elim) \in An.ai_int (θ c')) ->
  (ω c') ! l' = Some w' ->
  (ω c) ! l = Some w ->
  (w' \in Exposed -> w' = wk) ->
  (w \in Exposed -> w = wk) ->
  w' = w.
Proof.
  intros Hω Hint Hin Hext Hw' Hw Hk' Hk.
  destruct (Hint _ _ _ _ Hin) as [Hcc [_ Hec]].
  destruct (Nat.eq_dec c' c) as [-> | Hneq].
  - (* internal: the edge is predicted as it is *)
    destruct (Hω c) as [Hok Hexp].
    destruct (exposed_reflect w') as [Hx | Hnx].
    + (* exposed: so is the other end, as `aexposed` is closed under interactions *)
      assert (Hl : l \in aexposed (θ c))
        by (eapply AExp_int_l; [exact (Hcc eq_refl eq_refl) | exact (proj1 (Hexp _ _ Hw') Hx)]).
      rewrite (Hk' Hx), (Hk (proj2 (Hexp _ _ Hw) Hl)); reflexivity.
    + exact (web_map_internal_interact_eq _ _ _ _ _ _ Hok Hexp (Hcc eq_refl eq_refl) Hw' Hw Hnx).
  - (* foreign: both ends interact with the unknown side, hence are exposed *)
    destruct (Hω c) as [_ Hexp].
    destruct (Hω c') as [_ Hexp'].
    assert (Hl : l \in aexposed (θ c))
      by (eapply AExp_int_l; [exact (Hec Hneq eq_refl) | apply AExp_top_intro]).
    assert (Hl' : l' \in aexposed (θ c'))
      by (eapply AExp_int_r; [exact (Hext Hneq) | apply AExp_top_elim]).
    rewrite (Hk' (proj2 (Hexp' _ _ Hw') Hl')), (Hk (proj2 (Hexp _ _ Hw) Hl)); reflexivity.
Qed.

(* Cross-semantics Logical Relations *)
Section LRBase.

  Variable θ : analysis_context.
  Hypothesis θ_escape_ok : analysis_context_escape_ok θ.

  (* Web map of each unit, consistent with its analysis result *)
  Variable ω : web_map_context.
  Hypothesis ω_valid : valid_web_map_context ω θ.

  Definition R' (P : nat -> An.clval -> clval -> Prop) (i : nat) (r1 : An.cres) (r2 : cres) :=
    match r1, r2 with
    | An.COOT, COOT => True
    | An.CRes v1, CRes v2 => P i v1 v2
    | _, _ => False
    end.

  Definition E' (P : nat -> An.clval -> clval -> Prop) (A : An.analysis_result) (c : color) (bdr : bool) (δ : calls) (β1 : abenv) (Rs : An.avals) (W : web_map) (ex : bool) (i : nat) (ρ1 : An.cenv) (ρ2 : cenv) (e : exp) : Prop :=
    forall j1 r1 I1,
      j1 <= i ->
      An.cbstep_fuel A c bdr δ β1 ρ1 e j1 Rs r1 I1 ->
      exists j2 r2,
        cbstep_fuel W ex ρ2 e j2 r2 /\
        R' P (i - j1) r1 r2.

  Fixpoint V (i : nat) (cv1 : An.clval) (cv2 : clval) {struct i} : Prop :=
    An.wf_cval θ cv1 /\
    wf_cval cv2 /\
    match cv1, cv2 with
    | An.CTAG _ A1 (c1, l1) v1, CTAG _ W2 l2 v2 =>
        l1 = l2 /\
        (* the web map is the one of the defining unit *)
        W2 = ω c1 /\
        exists w2, W2 ! l2 = Some w2 /\
        match v1, v2 with
        | An.CVconstr t1 vs1, CVconstr t2 vs2 =>
            (* an exposed constructor has the constructor web *)
            (w2 \in Exposed -> w2 = w_con_ext) /\
            t1 = t2 /\
              length vs1 = length vs2 /\
              match i with
              | 0 => True
              | S i0 => Forall2 (V i0) vs1 vs2
              end

        | An.CVfun f1 β1 ρ1 xs1 e1, CVfun f2 ρ2 xs2 e2 =>
            (* an exposed closure has the web of its arity *)
            (w2 \in Exposed -> w2 = w_fun_ext (length xs2)) /\
            f1 = f2 /\ xs1 = xs2 /\ e1 = e2 /\

              (* every label of the body is assigned a web *)
              (has_label e1 \subset Dom_map W2) /\

              (* the source closure environment invariants *)
              An.cescaped_env c1 (An.fun_fv f1 xs1 e1) ρ1 /\
              An.cbinding_env c1 A1 (An.fun_fv f1 xs1 e1) β1 ρ1 /\

              match i with
              | 0 => True
              | S i0 =>
                  forall (δ : calls) j c l vs1 vs2 ρ3 ρ4,
                    j <= i0 ->
                    Forall2 (V (i0 - (i0 - j))) vs1 vs2 ->
                    set_lists xs1 vs1 (M.set f1 (An.CTag A1 c1 l1 (An.CVfun f1 β1 ρ1 xs1 e1)) ρ1) = Some ρ3 ->
                    set_lists xs2 vs2 (M.set f2 (CTag W2 l2 (CVfun f2 ρ2 xs2 e2)) ρ2) = Some ρ4 ->

                    (* construct new concrete and abstract callee context with respect to the
                       call site `(c, l)` and the callee's unit `c1` *)
                    let δ' := push (c, l) δ in
                    let δ_hat := acalls_of c1 δ' in

                    (* Invariants for the closure itself *)
                    (* 1. the closure is recorded *)
                    (An.AVfun l1 f1 β1 xs1 e1 \in An.ai_env A1 (f1, δ_hat)) ->

                    (* 2. the abstract callee context is recorded *)
                    (δ_hat \in ai_ctx A1 l2) ->

                    (* 3. foreign call: the closure has escaped its unit, so the call
                          crosses the program boundary (`bdr = negb (c1 =? c)` below) *)
                    (c1 <> c -> An.AVfun l1 f1 β1 xs1 e1 \in An.ai_esc A1) ->

                    (* Invariants for the arguments *)
                    (* 1. invariants for escaped values and variable bindings *)
                    Forall (An.cescaped c1) vs1 ->
                    Forall2 (fun x v => An.cbinding c1 A1 x δ_hat v) xs1 vs1 ->

                    (* 2. exposed closure: the arguments are exposed *)
                    (w2 \in Exposed -> Forall to_exposed vs2) ->

                    E' V A1 c1 (negb (c1 =? c)) δ' (abenv_set_list xs1 δ_hat (M.set f1 δ_hat β1))
                      (An.ai_ret A1 (l1, δ_hat)) W2 (exposedb w2) (i0 - (i0 - j)) ρ3 ρ4 e1
              end

        | _, _ => False
        end
    end.

  Definition R := (R' V).

  Definition E := (E' V).

  (* Lemmas about [wf_cval], [wf_cres], and [wf_cenv] *)
  Lemma V_wf_cval_l {i v1 v2}:
    V i v1 v2 ->
    An.wf_cval θ v1.
  Proof. intros; destruct i; simpl in *; fcrush. Qed.

  Lemma V_wf_cval_Forall_l {i vs1 vs2} :
    Forall2 (V i) vs1 vs2 ->
    Forall (An.wf_cval θ) vs1.
  Proof. intros H. induction H; eauto using V_wf_cval_l. Qed.

  Lemma V_wf_cres_l {i v1 v2}:
    V i v1 v2 ->
    An.wf_cres θ (An.CRes v1).
  Proof. intros; eauto using V_wf_cval_l; eauto. Qed.

  Lemma R_wf_cres_l {i r1 r2} :
    R i r1 r2 ->
    An.wf_cres θ r1.
  Proof.
    unfold R.
    intros.
    destruct r1; destruct r2; try contradiction;
      eauto using V_wf_cval_l.
  Qed.

  Lemma V_wf_cval_r {i v1 v2}:
    V i v1 v2 ->
    wf_cval v2.
  Proof. intros; destruct i; simpl in *; fcrush. Qed.

  Lemma V_wf_cval_Forall_r {i vs1 vs2} :
    Forall2 (V i) vs1 vs2 ->
    Forall wf_cval vs2.
  Proof. intros H. induction H; eauto using V_wf_cval_r. Qed.

  Lemma V_wf_cres_r {i v1 v2}:
    V i v1 v2 ->
    wf_cres (CRes v2).
  Proof. intros; eauto using V_wf_cval_r; eauto. Qed.

  Lemma R_wf_cres_r {i r1 r2} :
    R i r1 r2 ->
    wf_cres r2.
  Proof.
    unfold R.
    intros.
    destruct r1; destruct r2; try contradiction;
      eauto using V_wf_cval_r.
  Qed.

  (* Inversion Lemmas *)
  Lemma R_res_inv_l i v1 r2 :
    R i (An.CRes v1) r2 ->
    exists v2, r2 = CRes v2 /\ V i v1 v2.
  Proof. intros. fcrush. Qed.

  Lemma R_res_inv_l_V v1 r2 :
    (forall k, R k (An.CRes v1) r2) ->
    exists v2, r2 = CRes v2 /\ (forall k, V k v1 v2).
  Proof. intros. hauto. Qed.

  (* Environment Relation *)
  (* `β1` is the abstract environment of the source (CFA) side `ρ1`: the
     bindings of `ρ1` flow into `ai_env (θ c) (x, abenv_get β1 x)`. *)
  Definition G c i Γ1 β1 ρ1 ρ2 :=
    An.wf_cenv θ ρ1 /\
      wf_cenv ρ2 /\
      An.cescaped_env c Γ1 ρ1 /\
      An.cbinding_env c (θ c) Γ1 β1 ρ1 /\
      forall x,
        (x \in Γ1) ->
        exists v1 v2,
          M.get x ρ1 = Some v1 /\
            M.get x ρ2 = Some v2 /\
            V i v1 v2.

  (* Environment Lemmas *)
  Lemma G_subset Γ1 Γ2 {c i β1 ρ1 ρ2}:
    G c i Γ1 β1 ρ1 ρ2 ->
    Γ2 \subset Γ1 ->
    G c i Γ2 β1 ρ1 ρ2.
  Proof.
    unfold G.
    intros [Hwf1 [Hwf2 [Hesc [Hbind HG]]]] Hsub.
    split; [exact Hwf1 | split; [exact Hwf2 | split; [| split]]].
    - eapply An.cescaped_env_subset; eauto.
    - eapply An.cbinding_env_subset; eauto.
    - intros x Hx; apply HG; apply Hsub; exact Hx.
  Qed.

  Lemma G_wf_cenv_l {c i Γ1 β1 ρ1 ρ2}:
    G c i Γ1 β1 ρ1 ρ2 ->
    An.wf_cenv θ ρ1.
  Proof. unfold G. fcrush. Qed.

  Lemma G_wf_cenv_r {c i Γ1 β1 ρ1 ρ2}:
    G c i Γ1 β1 ρ1 ρ2 ->
    wf_cenv ρ2.
  Proof. unfold G. fcrush. Qed.

  Lemma G_cescaped_env {c i Γ1 β1 ρ1 ρ2}:
    G c i Γ1 β1 ρ1 ρ2 ->
    An.cescaped_env c Γ1 ρ1.
  Proof. unfold G. intros [_ [_ [Hesc _]]]. exact Hesc. Qed.

  Lemma G_cbinding_env {c i Γ1 β1 ρ1 ρ2}:
    G c i Γ1 β1 ρ1 ρ2 ->
    An.cbinding_env c (θ c) Γ1 β1 ρ1.
  Proof. unfold G. intros [_ [_ [_ [Hbind _]]]]. exact Hbind. Qed.

  Lemma G_get {c Γ1 i β1 ρ1 ρ2}:
    G c i Γ1 β1 ρ1 ρ2 ->
    forall x v1,
      (x \in Γ1) ->
      M.get x ρ1 = Some v1 ->
      exists v2,
        M.get x ρ2 = Some v2 /\
          V i v1 v2.
  Proof.
    unfold G.
    intros.
    destruct H as [Hwf [Href [Hesc [Hbind HG]]]].
    edestruct HG as [v1' [v2 [Heqv1 [Heqv2 HV]]]]; eauto; invc.
    fcrush.
  Qed.

  Lemma G_get_list {c i Γ1 β1 ρ1 ρ2} :
    G c i Γ1 β1 ρ1 ρ2 ->
    forall xs vs1,
      (FromList xs) \subset Γ1 ->
      get_list xs ρ1 = Some vs1 ->
      exists vs2,
        get_list xs ρ2 = Some vs2 /\
          Forall2 (V i) vs1 vs2.
  Proof.
    intros HG xs.
    induction xs; simpl; intros.
    - fcrush.
    - destruct (ρ1 ! a) eqn:Heq1; try discriminate.
      destruct (get_list xs ρ1) eqn:Heq3; try discriminate.
      inv H0.
      unfold Ensembles.Included, Ensembles.In in *.
      edestruct (G_get HG) as [v2 [Heqv2 HV]]; eauto.
      eapply (H a); fcrush.
      edestruct IHxs as [vs2 [Heqvs2 Vvs]]; eauto; fcrush.
  Qed.

  (* Binding `x` in context `δ` on both sides. *)
  Lemma G_set {c i Γ1 β1 ρ1 ρ2}:
    G c i Γ1 β1 ρ1 ρ2 ->
    forall {x δ v1 v2},
      V i v1 v2 ->
      An.cescaped c v1 ->
      An.cbinding c (θ c) x δ v1 ->
      G c i (x |: Γ1) (An.abenv_set x δ β1) (M.set x v1 ρ1) (M.set x v2 ρ2).
  Proof.
    unfold G.
    intros HG x δ v1 v2 HV Hesc Hbind.
    destruct HG as [Hwf1 [Hwf2 [Hescs [Hbinds HG]]]].
    split.
    eapply An.wf_cenv_set; eauto.
    eapply V_wf_cval_l; eauto.

    split.
    eapply wf_cenv_set; eauto.
    eapply V_wf_cval_r; eauto.

    split.
    eapply An.cescaped_env_set; eauto.

    split.
    eapply An.cbinding_env_set; eauto.

    intros y Hy.
    destruct (M.elt_eq y x); subst.
    - repeat rewrite M.gss in *.
      fcrush.
    - repeat (rewrite M.gso in *; auto).
      fcrush.
  Qed.

  (* Binding the variables `xs`, all in the same context `δ`, on both sides. *)
  Lemma G_set_lists {c i Γ1 β1 ρ1 ρ2}:
    G c i Γ1 β1 ρ1 ρ2 ->
    forall {xs δ vs1 vs2 ρ3 ρ4},
      Forall2 (V i) vs1 vs2 ->
      Forall (An.cescaped c) vs1 ->
      Forall2 (fun x v => An.cbinding c (θ c) x δ v) xs vs1 ->
      set_lists xs vs1 ρ1 = Some ρ3 ->
      set_lists xs vs2 ρ2 = Some ρ4 ->
      G c i (FromList xs :|: Γ1) (An.abenv_set_list xs δ β1) ρ3 ρ4.
  Proof.
    intros HG xs.
    induction xs as [| x xs IHxs];
      intros δ vs1 vs2 ρ3 ρ4 HVs Hesc Hbind Hset1 Hset2;
      simpl in Hset1, Hset2.
    - destruct vs1; try discriminate.
      destruct vs2; try discriminate.
      inv Hset1; inv Hset2.
      change (An.abenv_set_list [] δ β1) with β1.
      eapply G_subset; [exact HG |].
      intros y Hy; inv Hy; [inv H | exact H].
    - destruct vs1 as [| v1 vs1]; try discriminate.
      destruct vs2 as [| v2 vs2]; try discriminate.
      destruct (set_lists xs vs1 ρ1) as [ρ1' |] eqn:Heq1; try discriminate.
      destruct (set_lists xs vs2 ρ2) as [ρ2' |] eqn:Heq2; try discriminate.
      inv Hset1; inv Hset2.
      inv HVs; inv Hesc; inv Hbind.
      change (An.abenv_set_list (x :: xs) δ β1)
        with (An.abenv_set x δ (An.abenv_set_list xs δ β1)).
      eapply G_subset with (Γ1 := (x |: (FromList xs :|: Γ1))).
      + eapply G_set; eauto.
      + intros y Hy.
        inv Hy.
        * destruct H as [-> | Hin].
          -- apply Union_introl; apply In_singleton.
          -- apply Union_intror; apply Union_introl; exact Hin.
        * apply Union_intror; apply Union_intror; exact H.
  Qed.

  (* Monotonicity Lemmas *)
  Lemma V_mono_Forall_aux :
    forall i j (V : nat -> An.clval -> clval -> Prop) vs1 vs2,
      (forall k : nat,
          k < S i ->
          forall (j : nat) v1 v2, V k v1 v2 -> j <= k -> V j v1 v2) ->
      Forall2 (V i) vs1 vs2 ->
      j <= i ->
      Forall2 (V j) vs1 vs2.
  Proof.
    intros.
    revert vs2 H0.
    induction vs1; intros; inv H0; auto.
    rename l' into vs2.
    constructor; auto.
    eapply H; eauto; lia.
  Qed.

  Lemma V_mono i :
    forall {j v1 v2},
      V i v1 v2 ->
      j <= i ->
      V j v1 v2.
  Proof.
    induction i as [i IH] using lt_wf_rec; intros j v1 v2 HV Hj.
    destruct (Nat.eq_dec j i) as [-> | Hneq]; [exact HV |].
    destruct i as [| i]; [lia |].
    destruct v1 as [A1 [c1 l1] w1]; destruct v2 as [W2 l2 w2].
    simpl in HV.
    destruct HV as [Hwf1 [Hwf2 [Hl [HW [w [Hw HV]]]]]].
    destruct w1 as [f1 β1 ρ1 xs1 e1 | t1 vs1];
      destruct w2 as [f2 ρ2 xs2 e2 | t2 vs2];
      simpl in HV; try contradiction;
      destruct j as [| j]; simpl;
      refine (conj Hwf1 (conj Hwf2 (conj Hl (conj HW (ex_intro _ w (conj Hw _)))))).
    - (* closure, down to 0 *)
      destruct HV as [Hk [Hf [Hxs [He [Hsub [Hesc [Hloc _]]]]]]].
      exact (conj Hk (conj Hf (conj Hxs (conj He (conj Hsub (conj Hesc (conj Hloc I))))))).
    - (* closure *)
      destruct HV as [Hk [Hf [Hxs [He [Hsub [Hesc [Hloc HV]]]]]]].
      refine (conj Hk (conj Hf (conj Hxs (conj He (conj Hsub (conj Hesc (conj Hloc _))))))).
      intros δ j0 c l vs1 vs2 ρ3 ρ4 Hj0.
      rewrite (normalize_step j j0 Hj0).
      specialize (HV δ j0 c l vs1 vs2 ρ3 ρ4 ltac:(lia)).
      rewrite (normalize_step i j0 ltac:(lia)) in HV.
      exact HV.
    - (* constructor, down to 0 *)
      destruct HV as [Hk [Ht [Hlen _]]].
      exact (conj Hk (conj Ht (conj Hlen I))).
    - (* constructor *)
      destruct HV as [Hk [Ht [Hlen HVs]]].
      refine (conj Hk (conj Ht (conj Hlen _))).
      eapply V_mono_Forall_aux; [exact IH | exact HVs | lia].
  Qed.

  Lemma V_mono_Forall {vs1 vs2} i j :
    Forall2 (V i) vs1 vs2 ->
    j <= i ->
    Forall2 (V j) vs1 vs2.
  Proof.
    intros H.
    revert j.
    induction H; simpl; intros; auto.
    constructor; eauto.
    eapply V_mono; eauto.
  Qed.

  (* Constructor Lemmas *)
  Lemma Vconstr_V {i c l w t vs1 vs2} :
    (ω c) ! l = Some w ->
    (w \in Exposed -> w = w_con_ext) ->
    (w \in Exposed -> Forall to_exposed vs2) ->
    Forall2 (V i) vs1 vs2 ->
    V i (An.CTag (θ c) c l (An.CVconstr t vs1)) (CTag (ω c) l (CVconstr t vs2)).
  Proof.
    intros Hw Hk Hex HVs.
    assert (Hwf1 : An.wf_cval θ (An.CTag (θ c) c l (An.CVconstr t vs1)))
      by (apply An.WF_TAG;
          [reflexivity | apply An.wf_cval'_CVconstr; eapply V_wf_cval_Forall_l; eauto]).
    assert (Hwf2 : wf_cval (CTag (ω c) l (CVconstr t vs2)))
      by (eapply wf_cval_CVconstr; [eapply V_wf_cval_Forall_r; eauto | exact Hw | exact Hex]).
    assert (Hlen : length vs1 = length vs2) by (eapply Forall2_length; eauto).
    destruct i as [| i]; simpl.
    - exact (conj Hwf1 (conj Hwf2 (conj eq_refl (conj eq_refl
               (ex_intro _ w (conj Hw (conj Hk (conj eq_refl (conj Hlen I))))))))).
    - refine (conj Hwf1 (conj Hwf2 (conj eq_refl (conj eq_refl
                (ex_intro _ w (conj Hw (conj Hk (conj eq_refl (conj Hlen _))))))))).
      eapply V_mono_Forall; [exact HVs | lia].
  Qed.

  Lemma V_Vconstr_inv {i A1 c1 l1 t vs1 v2} :
    V i (An.CTag A1 c1 l1 (An.CVconstr t vs1)) v2 ->
    exists w vs2,
      v2 = CTag (ω c1) l1 (CVconstr t vs2) /\
        (ω c1) ! l1 = Some w /\
        (w \in Exposed -> w = w_con_ext) /\
        match i with
        | 0 => True
        | S i0 => Forall2 (V i0) vs1 vs2
        end.
  Proof.
    intros HV.
    destruct v2 as [W2 l2 w2].
    destruct i as [| i]; simpl in HV;
      destruct HV as [_ [_ [Hl [HW [w [Hw HV]]]]]]; subst l2 W2;
      destruct w2 as [f2 ρ2 xs2 e2 | t2 vs2]; simpl in HV; try contradiction;
      destruct HV as [Hk [Ht [_ HVs]]]; subst t2;
      exact (ex_intro _ w (ex_intro _ vs2 (conj eq_refl (conj Hw (conj Hk HVs))))).
  Qed.

  Lemma R_mono {r1 r2} i j :
    R i r1 r2 ->
    j <= i ->
    R j r1 r2.
  Proof.
    unfold R.
    intros.
    destruct r1; auto.
    destruct r2; auto.
    eapply V_mono; eauto.
  Qed.

  Lemma E_mono {A Rs c bdr W ex δ β ρ1 ρ2 e} i j:
    E A c bdr δ β Rs W ex i ρ1 ρ2 e ->
    j <= i ->
    E A c bdr δ β Rs W ex j ρ1 ρ2 e.
  Proof.
    unfold E, R, E', R'.
    intros.
    destruct (H j1 r1 I1) as [j2 [r2 [Hr2 HR]]]; auto; try lia.
    exists j2, r2; split; eauto.
    apply R_mono with (i - j1); try lia; auto.
  Qed.

  Lemma G_mono {c Γ1 β1 ρ1 ρ2} i j:
    G c i Γ1 β1 ρ1 ρ2 ->
    j <= i ->
    G c j Γ1 β1 ρ1 ρ2.
  Proof.
    unfold G.
    intros.
    destruct H as [Hwf1 [Hwf2 [Hesc [Hex HG]]]].
    repeat (split; auto); intros.
    edestruct HG as [v1 [v2 [Heqv1 [Heqv2 HV]]]]; eauto; invc.
    eexists; repeat (split; eauto).
    eauto using V_mono.
  Qed.

  (* Exposed Lemmas *)

  (* A related value whose label is exposed in its own unit is exposed. *)
  Lemma V_exposed_label {i A1 c1 l1 cv1 v2} :
    V i (An.CTAG _ A1 (c1, l1) cv1) v2 ->
    (l1 \in aexposed A1) ->
    to_exposed v2.
  Proof.
    intros HV Hl.
    pose proof (An.wf_cval_CTag_inv (V_wf_cval_l HV)) as [Hθ _].
    pose proof (V_wf_cval_r HV) as Hwf2.
    destruct (ω_valid c1) as [_ Hexp].
    unfold web_map_exposed in *.
    destruct v2 as [W2 l2 cv2].
    assert (Hlw : l1 = l2 /\ W2 = ω c1)
      by (destruct i; cbn in HV; destruct HV as (_ & _ & Heql & HeqW & _); split; assumption).
    destruct Hlw as [<- ->].
    (* the target value is well-formed, so it is exposed once its web is *)
    inv Hwf2.
    apply H3.
    eapply Hexp; eauto.
  Qed.

  (* A value held by the unit wearing `c` that flows into `avs` is exposed,
     provided every label in `avs` is exposed:
     - a foreign value has escaped from its own unit;
     - an own closure is either recorded in `avs`, or has escaped. *)
  Lemma V_exposed {c avs i v1 v2} :
    V i v1 v2 ->
    An.cescaped c v1 ->
    An.cflows c (θ c) avs v1 ->
    aexposed_avals (θ c) avs ->
    to_exposed v2.
  Proof.
    intros HV Hesc Hfl Havs.
    destruct v1 as [A1 [c1 l1] cv1].
    pose proof (An.wf_cval_CTag_inv (V_wf_cval_l HV)) as [Hθ _].
    eapply V_exposed_label; [exact HV |].
    destruct cv1 as [f β ρ xs e | t vs]; cbn in Hesc, Hfl;
      (destruct (Nat.eq_dec c1 c) as [-> | Hneq];
       [ destruct (proj1 Hfl eq_refl) as [Hin | [Hin _]]; rewrite <- Hθ;
         [ exact (Havs _ Hin) | exact (AExp_esc _ _ Hin) ]
       | exact (AExp_esc _ _ (Hesc Hneq)) ]).
  Qed.

  (* A value escaping from the unit wearing `c` to the one wearing `c'` is exposed. *)
  Lemma V_exposed_escaped {c c' i v1 v2} :
    c <> c' ->
    V i v1 v2 ->
    An.cescaped c v1 ->
    An.cescaped c' v1 ->
    to_exposed v2.
  Proof.
    intros Hcc' HV Hesc Hesc'.
    destruct v1 as [A1 [c1 l1] cv1].
    eapply V_exposed_label; [exact HV |].
    destruct cv1 as [f β ρ xs e | t vs]; cbn in Hesc, Hesc';
      (destruct (Nat.eq_dec c1 c) as [-> | Hneq];
       [ exact (AExp_esc _ _ (Hesc' Hcc'))
       | exact (AExp_esc _ _ (Hesc Hneq)) ]).
  Qed.

  (* Values flowing into a value set whose labels are all exposed are exposed
     (e.g. the fields of an exposed constructor). *)
  Lemma V_exposed_Forall {c avs i vs1 vs2} :
    Forall2 (V i) vs1 vs2 ->
    Forall (An.cescaped c) vs1 ->
    Forall (An.cflows c (θ c) avs) vs1 ->
    aexposed_avals (θ c) avs ->
    Forall to_exposed vs2.
  Proof.
    intros HV.
    induction HV as [| v1 v2 vs1 vs2 Hv HV IH]; intros Hesc Hfl Havs; constructor.
    - exact (V_exposed Hv (Forall_inv Hesc) (Forall_inv Hfl) Havs).
    - exact (IH (Forall_inv_tail Hesc) (Forall_inv_tail Hfl) Havs).
  Qed.

  (* Results returned into an exposed return set are exposed. *)
  Lemma R_exposed {c Rs i r1 r2} :
    R i r1 r2 ->
    An.cresult c (θ c) Rs r1 ->
    aexposed_avals (θ c) Rs ->
    to_exposed_cres r2.
  Proof.
    unfold R, R'.
    intros HR Hres HRs.
    destruct r1 as [| v1], r2 as [| v2]; cbn in HR; try contradiction; constructor.
    destruct Hres as [Hesc Hfl].
    exact (V_exposed HR Hesc Hfl HRs).
  Qed.

  (* Arguments bound to exposed parameters, all in the entry context `δ`, are
     exposed (e.g. internal calls to exposed closures, where the hypothesis on
     `xs` follows from `AExp_param`). *)
  Lemma V_exposed_Forall_cbinding {c i xs δ vs1 vs2} :
    Forall2 (V i) vs1 vs2 ->
    Forall (An.cescaped c) vs1 ->
    Forall2 (fun x v => An.cbinding c (θ c) x δ v) xs vs1 ->
    (forall x, List.In x xs -> aexposed_avals (θ c) (An.ai_env (θ c) (x, δ))) ->
    Forall to_exposed vs2.
  Proof.
    intros HV.
    revert xs.
    induction HV as [| v1 v2 vs1 vs2 Hv HV IH]; intros xs Hesc Hb Hxs.
    - constructor.
    - inv Hesc; inv Hb.
      constructor.
      + eapply V_exposed;
          [exact Hv | eassumption | eapply An.cbinding_cflows; eassumption |].
        unfold aexposed_avals.
        intros av Hav.
        eapply Hxs; [left; reflexivity | exact Hav].
      + eapply IH; [eassumption | eassumption |].
        unfold aexposed_avals.
        intros x' Hin av Hav.
        eapply Hxs; [right; exact Hin | exact Hav].
  Qed.

  (* Arguments of a foreign call are exposed. *)
  Lemma V_exposed_Forall_escaped {c c' i vs1 vs2} :
    c <> c' ->
    Forall2 (V i) vs1 vs2 ->
    Forall (An.cescaped c) vs1 ->
    Forall (An.cescaped c') vs1 ->
    Forall to_exposed vs2.
  Proof.
    intros Hcc' HV.
    induction HV as [| v1 v2 vs1 vs2 Hv HV IH]; intros Hesc Hesc'.
    - constructor.
    - inv Hesc; inv Hesc'.
      constructor; eauto using V_exposed_escaped.
  Qed.

End LRBase.

(* TODO: refactor *)
(* Kinded web_map *)
(* Every label of `e` that is exposed in `W` has the exposed web of its kind:
   closures and call sites by arity, constructors and their eliminations all
   alike. *)
Inductive web_map_kinded (W : web_map) : exp -> Prop :=
| Web_Map_Kinded_ret :
  forall x,
    web_map_kinded W (Eret x)

| Web_Map_Kinded_fun :
  forall {f l xs e k},
    exposed_as W l (w_fun_ext (length xs)) ->
    web_map_kinded W e ->
    web_map_kinded W k ->
    web_map_kinded W (Efun f l xs e k)

| Web_Map_Kinded_app :
  forall {f l xs},
    exposed_as W l (w_fun_ext (length xs)) ->
    web_map_kinded W (Eapp f l xs)

| Web_Map_Kinded_letapp :
  forall {x f l xs k},
    exposed_as W l (w_fun_ext (length xs)) ->
    web_map_kinded W k ->
    web_map_kinded W (Eletapp x f l xs k)

| Web_Map_Kinded_constr :
  forall {x l t xs k},
    exposed_as W l w_con_ext ->
    web_map_kinded W k ->
    web_map_kinded W (Econstr x l t xs k)

| Web_Map_Kinded_proj :
  forall {x l n y k},
    exposed_as W l w_con_ext ->
    web_map_kinded W k ->
    web_map_kinded W (Eproj x l n y k)

| Web_Map_Kinded_case_nil :
  forall {x l},
    exposed_as W l w_con_ext ->
    web_map_kinded W (Ecase x l [])

| Web_Map_Kinded_case_cons :
  forall {x l t e cl},
    exposed_as W l w_con_ext ->
    web_map_kinded W e ->
    web_map_kinded W (Ecase x l cl) ->
    web_map_kinded W (Ecase x l ((t, e) :: cl)).

Hint Constructors web_map_kinded : core.

Lemma exposed_as_intro {W l w wk} :
  W ! l = Some w ->
  (w \in Exposed -> w = wk) ->
  exposed_as W l wk.
Proof. intros Hw Hk w' Hw' Hx. rewrite Hw in Hw'; inv Hw'. exact (Hk Hx). Qed.

(* Scoped web_map *)
(* This essentially combines `well_scoped e`, `has_label e ⊆ Dom_map W`, and
   `web_map_kinded W e`, to aid induction *)
Inductive web_map_well_scoped (W : web_map) (Γ : vars) : exp -> Prop :=
| Web_Map_Well_Scoped_ret :
  forall x,
    (x \in Γ) ->
    web_map_well_scoped W Γ (Eret x)

| Web_Map_Well_Scoped_fun :
  forall {f l w xs e k},
    W ! l = Some w ->
    (w \in Exposed -> w = w_fun_ext (length xs)) ->
    web_map_well_scoped W (FromList xs :|: (f |: Γ)) e ->
    web_map_well_scoped W (f |: Γ) k ->
    web_map_well_scoped W Γ (Efun f l xs e k)

| Web_Map_Well_Scoped_app :
  forall {f l w xs},
    W ! l = Some w ->
    (w \in Exposed -> w = w_fun_ext (length xs)) ->
    (f \in Γ) ->
    (FromList xs \subset Γ) ->
    web_map_well_scoped W Γ (Eapp f l xs)

| Web_Map_Well_Scoped_letapp :
  forall {x f l w xs k},
    W ! l = Some w ->
    (w \in Exposed -> w = w_fun_ext (length xs)) ->
    (f \in Γ) ->
    (FromList xs \subset Γ) ->
    web_map_well_scoped W (x |: Γ) k ->
    web_map_well_scoped W Γ (Eletapp x f l xs k)

| Web_Map_Well_Scoped_constr :
  forall {x l w t xs k},
    W ! l = Some w ->
    (w \in Exposed -> w = w_con_ext) ->
    (FromList xs \subset Γ) ->
    web_map_well_scoped W (x |: Γ) k ->
    web_map_well_scoped W Γ (Econstr x l t xs k)

| Web_Map_Well_Scoped_proj :
  forall {l w x y k n},
    W ! l = Some w ->
    (w \in Exposed -> w = w_con_ext) ->
    (y \in Γ) ->
    web_map_well_scoped W (x |: Γ) k ->
    web_map_well_scoped W Γ (Eproj x l n y k)

| Web_Map_Well_Scoped_case_nil :
  forall {l w x},
    W ! l = Some w ->
    (w \in Exposed -> w = w_con_ext) ->
    (x \in Γ) ->
    web_map_well_scoped W Γ (Ecase x l [])

| Web_Map_Well_Scoped_case_cons :
  forall {x l w e t cl},
    W ! l = Some w ->
    (w \in Exposed -> w = w_con_ext) ->
    (x \in Γ) ->
    web_map_well_scoped W Γ e ->
    web_map_well_scoped W Γ (Ecase x l cl) ->
    web_map_well_scoped W Γ (Ecase x l ((t, e) :: cl)).

Hint Constructors web_map_well_scoped : core.

(* the kind of a label from `web_map_kinded`, at its web *)
Ltac exposed_as_use :=
  match goal with
  | [Hk : exposed_as ?W ?l _, Hw : ?W ! ?l = Some ?w |- ?w \in Exposed -> _] =>
      exact (Hk w Hw)
  end.

Lemma web_map_well_scoped_inv W Γ e:
  web_map_well_scoped W Γ e <->
  (has_label e \subset Dom_map W) /\ well_scoped Γ e /\ web_map_kinded W e.
Proof.
  split.
  - intros H; split; [| split].
    + induction H; intros l' Hl; inv Hl;
        try (eexists; eassumption);
        first [ eapply IHweb_map_well_scoped; eassumption
              | eapply IHweb_map_well_scoped1; eassumption
              | eapply IHweb_map_well_scoped2; eassumption ].
    + induction H; constructor; auto.
    + induction H; constructor; eauto using exposed_as_intro.
  - intros [Hl [Hs Hk]].
    revert Hl Hk.
    induction Hs; intros Hl Hk; inv Hk.
    + constructor; auto.
    + destruct (Hl l (Lab_fun1 _ _ _ _ _)) as [w Hw].
      econstructor; [exact Hw | exposed_as_use | apply IHHs1 | apply IHHs2]; try assumption;
        intros l' Hl'; apply Hl; eauto.
    + destruct (Hl l (Lab_app1 _ _ _)) as [w Hw].
      econstructor; [exact Hw | exposed_as_use | assumption | assumption].
    + destruct (Hl l (Lab_letapp1 _ _ _ _ _)) as [w Hw].
      econstructor; [exact Hw | exposed_as_use | assumption | assumption | apply IHHs]; try assumption;
        intros l' Hl'; apply Hl; eauto.
    + destruct (Hl l (Lab_constr1 _ _ _ _ _)) as [w Hw].
      econstructor; [exact Hw | exposed_as_use | assumption | apply IHHs]; try assumption;
        intros l' Hl'; apply Hl; eauto.
    + destruct (Hl l (Lab_proj1 _ _ _ _ _)) as [w Hw].
      econstructor; [exact Hw | exposed_as_use | assumption | apply IHHs]; try assumption;
        intros l' Hl'; apply Hl; eauto.
    + destruct (Hl l (Lab_case1 _ _ _)) as [w Hw].
      econstructor; [exact Hw | exposed_as_use | assumption].
    + destruct (Hl l (Lab_case1 _ _ _)) as [w Hw].
      econstructor; [exact Hw | exposed_as_use | assumption | apply IHHs1 | apply IHHs2]; try assumption;
        intros l' Hl'; apply Hl; eauto.
Qed.

Lemma web_map_well_scoped_intro W Γ e :
  has_label e \subset Dom_map W ->
  web_map_kinded W e ->
  occurs_free e \subset Γ ->
  web_map_well_scoped W Γ e.
Proof.
  intros Hlabel Hkind Hfree.
  apply web_map_well_scoped_inv.
  split; [exact Hlabel | split; [apply well_scoped_intro; exact Hfree | exact Hkind]].
Qed.

(* A constructor and its elimination share a web: the elimination edge is
   predicted by the analysis of the eliminating unit `c`, and, if the
   constructor is foreign, also by the analysis of its own unit `c'`; when
   exposed, both ends have the constructor web. *)
Lemma web_map_elim_eq {θ ω c c' l l' w w' I} :
  valid_web_map_context ω θ ->
  approx_int c (An.ai_int (θ c)) (((c', l'), (c, l)) |: I) ->
  (c' <> c -> (l', l_top_elim) \in An.ai_int (θ c')) ->
  (ω c') ! l' = Some w' ->
  (ω c) ! l = Some w ->
  (w' \in Exposed -> w' = w_con_ext) ->
  (w \in Exposed -> w = w_con_ext) ->
  w' = w.
Proof.
  intros Hω Hint Hext Hw' Hw Hk' Hk.
  assert (Hin : ((c', l'), (c, l)) \in (((c', l'), (c, l)) |: I))
    by (apply Union_introl; constructor).
  exact (web_map_edge_eq w_con_ext Hω Hint Hin Hext Hw' Hw Hk' Hk).
Qed.

Section Compat.

  (* Compatibility Lemmas *)

  (* `Rs` is quantified inside as function bodies are checked against other return sets. *)
  Definition well_annotated A c W Γ e : Prop :=
    forall θ (bdr : bool) (δ : calls) (β : An.abenv) Rs ω (ex : bool),
      θ c = A ->
      An.analysis_context_escape_ok θ ->
      (if bdr then (Rs \subset (An.ai_esc A)) else True) ->

      valid_web_map_context ω θ ->
      ω c = W ->

      (* an exposed body returns only exposed values *)
      (if ex then aexposed_avals A Rs else True) ->

      forall i ρ1 ρ2,
        G θ ω c i Γ β ρ1 ρ2 -> (* note θ is constrained by the environment as well *)
        E θ ω A c bdr δ β Rs W ex i ρ1 ρ2 e.

  Lemma ret_compat A c W Γ x :
    (x \in Γ) ->
    well_annotated A c W Γ (Eret x).
  Proof.
    unfold well_annotated, E, E'.
    intros Hx θ bdr δ β Rs ω ex Heqθ Hescθ Hbdr Hω HW Hex i ρ1 ρ2 HG j1 r1 I1 Hj1 Hstep.
    subst A W.
    destruct (An.cbstep_fuel_inv Hstep) as [[-> [-> ->]] | [n1 [-> [Hb [_ [_ [Hok _]]]]]]].
    - exists 0, COOT; split; [apply CbstepF_OOT | exact I].
    - inv Hb.
      match goal with
      | [Hget : M.get x ρ1 = Some ?v1 |- _] =>
          destruct (G_get _ _ HG x v1 Hx Hget) as [v2 [Hget2 HV]]
      end.
      exists 1, (CRes v2); split.
      + apply CbstepF_Step.
        * constructor; exact Hget2.
        * destruct ex; [| exact I].
          constructor.
          destruct Hok as [Hesc_v Hfl_v].
          exact (V_exposed θ ω Hω HV Hesc_v Hfl_v Hex).
      + unfold R'; simpl.
        eapply V_mono; [exact HV | lia].
  Qed.

  (* A closure defined in the unit `c` under the environments related by `G`
     is related.  When it is called, its body runs in the entry context
     `δ_hat`, against `ai_ret A (l, δ_hat)`:
     - a foreign call runs it at the boundary, and then the closure has
       escaped, so by `escapes_ok` its returns escape too;
     - an exposed closure returns only exposed values (`AExp_ret`, at the
       entry context `δ_hat`, which `V` records in `ai_ctx A l`). *)
  Lemma Vfun_V θ ω W w Γ f l A c xs e β :
    occurs_free e \subset FromList xs :|: (f |: Γ) ->
    has_label e \subset Dom_map W ->
    θ c = A ->
    An.analysis_context_escape_ok θ ->
    ω c = W ->
    valid_web_map_context ω θ ->
    W ! l = Some w ->
    (w \in Exposed -> w = w_fun_ext (length xs)) ->
    well_annotated A c W (FromList xs :|: (f |: Γ)) e ->
    forall {i ρ1 ρ2},
      An.wf_cval θ (An.CTag A c l (An.CVfun f β ρ1 xs e)) ->
      wf_cval (CTag W l (CVfun f ρ2 xs e)) ->
      G θ ω c i Γ β ρ1 ρ2 ->
      V θ ω i (An.CTag A c l (An.CVfun f β ρ1 xs e)) (CTag W l (CVfun f ρ2 xs e)).
  Proof.
    unfold well_annotated.
    intros HS HL Hθ Hesc Hω Hweb Hw Hk He i.
    induction i; simpl; subst; intros; auto;
      (* the closure environment invariants, at the free variables of the closure *)
      assert (Hesc_env : An.cescaped_env c (An.fun_fv f xs e) ρ1)
        by (eapply An.cescaped_env_subset;
            [eapply G_cescaped_env; eauto | eapply An.fun_fv_subset; eauto]);
      assert (Hloc_env : An.cbinding_env c (θ c) (An.fun_fv f xs e) β ρ1)
        by (eapply An.cbinding_env_subset;
            [eapply G_cbinding_env; eauto | eapply An.fun_fv_subset; eauto]);
      repeat (split; auto);
      exists w; repeat (split; eauto);
      intros; (repeat split; auto).

    eapply (He _ _ _ _ _ _ _ eq_refl Hesc) with (i := (i - (i - j))) (ρ1 := ρ3) (ρ2 := ρ4); eauto.
    - (* a foreign call crosses the boundary: the closure has escaped, so its
         returns escape too *)
      match goal with
      | |- context [negb (c =? ?c')] =>
          destruct (Nat.eqb_spec c c') as [_ | Hneq]; simpl; [exact I |];
          match goal with
          | [Hfesc : c <> c' -> _ |- _] => specialize (Hfesc Hneq)
          end
      end.
      destruct (Hesc c) as [_ [Hres _]].
      match goal with
      | [Hfesc : An.AVfun l f β xs e \in An.ai_esc (θ c) |- _] =>
          exact (proj2 (proj2 (proj2 (Hres _ _ _ _ _ Hfesc _))))
      end.
    - (* an exposed closure returns only exposed values *)
      destruct (exposed_reflect w) as [Hwx | _]; [| exact I].
      intros av Hav.
      destruct (Hweb c) as [_ Hexp].
      apply AExp_ret with (l := l) (δ := acalls_of c (push (c0, l0) δ));
        [ apply (Hexp _ _ Hw); exact Hwx | assumption | exact Hav ].
    - (* the parameters and the closure itself, all bound in the entry context *)
      eapply G_set_lists; eauto.
      eapply G_set; eauto.
      + eapply G_mono; [eassumption | lia].
      + eapply (V_mono _ _ i); [| lia].
        eapply IHi; eauto.
        eapply G_mono; [eassumption | lia].
      + apply An.cescaped_defining.
      + unfold An.cbinding, An.cflows; simpl.
        split; [intros _; left; assumption | intros Hneq; exfalso; apply Hneq; reflexivity].
  Qed.

  Lemma fun_compat A c W w Γ e k f l xs :
    W ! l = Some w ->
    (w \in Exposed -> w = w_fun_ext (length xs)) ->
    occurs_free e \subset FromList xs :|: (f |: Γ) ->
    has_label e \subset Dom_map W ->
    well_annotated A c W (FromList xs :|: (f |: Γ)) e ->
    well_annotated A c W (f |: Γ) k ->
    well_annotated A c W Γ (Efun f l xs e k).
  Proof.
    unfold well_annotated, E, E'.
    intros Hw Hkind HS HLe He Hk θ bdr δ β Rs ω ex Heqθ Hescθ Hbdr Hω HW Hex i ρ1 ρ2 HG j1 r1 I1 Hj1 Hstep.
    subst A W.
    destruct (An.cbstep_fuel_inv Hstep) as [[-> [-> ->]] | [n1 [-> [Hb _]]]].
    - exists 0, COOT; split; [apply CbstepF_OOT | exact I].
    - inv Hb.
      match goal with
      | [Hk1 : An.cbstep_fuel _ _ _ _ _ _ k _ _ _ _ |- _] => rename Hk1 into Hstep_k
      end.
      match goal with
      | [Hs : An.AVfun l f β xs e \in _ |- _] => rename Hs into Hsite
      end.
      assert (Hwfρ1 : An.wf_cenv θ ρ1) by exact (G_wf_cenv_l _ _ HG).
      assert (Hwfρ2 : wf_cenv ρ2) by exact (G_wf_cenv_r _ _ HG).

      (* the new closure is related at the remaining index *)
      assert (HV : V θ ω (i - 1) (An.CTag (θ c) c l (An.CVfun f β ρ1 xs e))
                     (CTag (ω c) l (CVfun f ρ2 xs e))).
      { eapply Vfun_V; eauto.
        eapply G_mono; [exact HG | lia]. }

      (* it is bound at `f`, in the current context *)
      assert (HG' : G θ ω c (i - 1) (f |: Γ) (An.abenv_set f (An.acalls_of c δ) β)
                      (M.set f (An.CTag (θ c) c l (An.CVfun f β ρ1 xs e)) ρ1)
                      (M.set f (CTag (ω c) l (CVfun f ρ2 xs e)) ρ2)).
      { eapply G_set;
          [ eapply G_mono; [exact HG | lia] | exact HV | apply An.cescaped_defining | ].
        unfold An.cbinding, An.cflows; simpl.
        split; [intros _; left; exact Hsite | intros Hneq; exfalso; apply Hneq; reflexivity]. }

      (* the continuation *)
      destruct (Hk θ bdr δ (An.abenv_set f (An.acalls_of c δ) β) Rs ω ex eq_refl Hescθ Hbdr Hω eq_refl Hex
                  (i - 1) _ _ HG' n1 r1 I1 ltac:(lia) Hstep_k)
        as [j2 [r2 [Hrun HR]]].
      exists (S j2), r2; split.
      + apply CbstepF_Step.
        * eapply Cbstep_fun; [exact Hw | exact Hrun].
        * destruct ex; [eapply cbstep_fuel_to_exposed_cres; eauto | exact I].
      + eapply R_mono; [exact HR | lia].
  Qed.

  (* The callee of a call at site `l`, made from context `δ`, is recorded at
     its entry context `acalls_of c' (push (c, l) δ)`, and so is that entry
     context, for its body:
     - an escaped callee: by `escapes_ok`, at every context;
     - a known (internal, non-escaped) callee: by the static analysis of the
       call site, which the dynamic checks do not record (TODO). *)
  Lemma call_entry_ok {θ c Γ β ρ1 f c' l' f' β' ρ1' xs' e} δ l :
    An.analysis_context_escape_ok θ ->
    An.cescaped_env c Γ ρ1 ->
    An.cbinding_env c (θ c) Γ β ρ1 ->
    (f \in Γ) ->
    M.get f ρ1 = Some (An.CTag (θ c') c' l' (An.CVfun f' β' ρ1' xs' e)) ->
    (An.AVfun l' f' β' xs' e \in An.ai_env (θ c') (f', acalls_of c' (push (c, l) δ))) /\
      (acalls_of c' (push (c, l) δ) \in An.ai_ctx (θ c') l').
  Proof.
    intros Hescθ Hesc_env Hbind_env Hf Hget.
    destruct (Hescθ c') as [_ [Hesc_fun _]].
    pose proof (fun (Hfesc : An.AVfun l' f' β' xs' e \in An.ai_esc (θ c')) =>
                  Hesc_fun _ _ _ _ _ Hfesc (acalls_of c' (push (c, l) δ)))
      as Hesc_entry.
    destruct (Nat.eq_dec c' c) as [-> | Hneq].
    - pose proof (An.cbinding_env_get _ _ Hbind_env Hf Hget) as Hbind_f.
      unfold An.cbinding, An.cflows in Hbind_f; simpl in Hbind_f.
      destruct (proj1 Hbind_f eq_refl) as [Hknown | [Hfesc _]].
      + (* known callee: needs the static check of the call site (`Acheck_app`),
           or a dynamic check of these two facts in `Cbstep_app_Internal` *)
        admit.
      + destruct (Hesc_entry Hfesc) as [Hctx [Henv _]].
        split; assumption.
    - pose proof (An.cescaped_env_get _ _ Hesc_env Hf Hget) as Hesc_f.
      unfold An.cescaped in Hesc_f; simpl in Hesc_f.
      destruct (Hesc_entry (Hesc_f Hneq)) as [Hctx [Henv _]].
      split; assumption.
  Admitted.

  (* A call at the site `l` of the unit `c`, made from context `δ`, whose edge
     is predicted by `c`, runs as the callee's body does, in the callee's entry
     context `acalls_of c' (push (c, l) δ)`, under the callee's web map, and the
     call site and the callee share a web (`web_map_edge_eq`): when exposed,
     both have the web of the call's arity, which is the callee's since the
     call happens.  The arguments and the result are exposed when the web is:
     - an internal call: the parameters of an exposed closure are exposed;
     - a foreign call: the arguments escape. *)
  Lemma call_compat {θ ω c Γ i β ρ1 ρ2 f l w xs Iall δ A' c' l' f' β' ρ1' xs' e vs1 ρ3 bdr' j v I1} :
    valid_web_map_context ω θ ->
    An.analysis_context_escape_ok θ ->
    G θ ω c (S i) Γ β ρ1 ρ2 ->
    (f \in Γ) ->
    (FromList xs \subset Γ) ->
    (ω c) ! l = Some w ->
    (w \in Exposed -> w = w_fun_ext (length xs)) ->
    approx_int c (An.ai_int (θ c)) Iall ->
    (((c', l'), (c, l)) \in Iall) ->
    M.get f ρ1 = Some (An.CTag A' c' l' (An.CVfun f' β' ρ1' xs' e)) ->
    get_list xs ρ1 = Some vs1 ->
    set_lists xs' vs1 (M.set f' (An.CTag A' c' l' (An.CVfun f' β' ρ1' xs' e)) ρ1') = Some ρ3 ->
    An.cbstep_fuel A' c' bdr' (push (c, l) δ)
      (abenv_set_list xs' (acalls_of c' (push (c, l) δ))
         (abenv_set f' (acalls_of c' (push (c, l) δ)) β'))
      ρ3 e j (An.ai_ret A' (l', acalls_of c' (push (c, l) δ))) (An.CRes v) I1 ->
    ((c' = c /\
        Forall2 (fun x' v => An.cbinding c (θ c) x' (acalls_of c' (push (c, l) δ)) v) xs' vs1 /\
        bdr' = false) \/
       (c <> c' /\
          (An.AVfun l' f' β' xs' e \in An.ai_esc A') /\
          ((l', l_top_elim) \in An.ai_int A') /\
          Forall (An.cescaped c') vs1 /\
          An.approx_env (occurs_free e) (An.ai_env A')
            (abenv_set_list xs' (acalls_of c' (push (c, l) δ))
               (abenv_set f' (acalls_of c' (push (c, l) δ)) β'))
            ρ3 /\
          bdr' = true)) ->
    j <= i ->
    exists ρ2' vs2 ρ4 j2 v2,
      M.get f ρ2 = Some (CTag (ω c') l' (CVfun f' ρ2' xs' e)) /\
        get_list xs ρ2 = Some vs2 /\
        set_lists xs' vs2 (M.set f' (CTag (ω c') l' (CVfun f' ρ2' xs' e)) ρ2') = Some ρ4 /\
        (ω c') ! l' = Some w /\
        cbstep_fuel (ω c') (exposedb w) ρ4 e j2 (CRes v2) /\
        (w \in Exposed -> Forall to_exposed vs2 /\ to_exposed v2) /\
        V θ ω (i - j) v v2.
  Proof.
    intros Hω Hescθ HG Hf Hxs Hw Hk Hint Hin Hget1 Hgl1 Hset1 Hrun1 Hcall Hj.
    (* the callee is a related closure, tagged with the web map of its unit *)
    destruct (G_get _ _ HG f _ Hf Hget1) as [fv2 [Hget2 HV]].
    pose proof (An.wf_cval_CTag_inv (V_wf_cval_l _ _ HV)) as [HA' _]; subst A'.
    destruct fv2 as [W2 l2 w2'].
    destruct w2' as [f2 ρ2' xs2 e2 | t2 vs2]; simpl in HV;
      [| destruct HV as [_ [_ [_ [_ [w0 [_ []]]]]]]].
    destruct HV as [_ [Hwf2 [Heql [HW [w2 [Hw2 [Hkind2 [Heqf [Heqxs [Heqe [_ [_ [_ HVb]]]]]]]]]]]]].
    subst l2 W2 f2 xs2 e2.

    (* the callee and its entry context are recorded *)
    destruct (call_entry_ok δ l Hescθ (G_cescaped_env _ _ HG) (G_cbinding_env _ _ HG) Hf Hget1)
      as [Hsite Hctx].

    (* the call has the callee's arity, hence, when exposed, its web *)
    assert (Hlen_call : length xs = length xs')
      by exact (eq_trans (get_list_length_eq _ _ _ Hgl1) (eq_sym (set_lists_length_eq _ _ _ _ Hset1))).
    assert (Hk2 : w2 \in Exposed -> w2 = w_fun_ext (length xs))
      by (rewrite Hlen_call; exact Hkind2).

    (* the arguments *)
    destruct (G_get_list _ _ HG xs vs1 Hxs Hgl1) as [vs2 [Hgl2 HVs]].
    assert (Hlen : length xs' = length vs2).
    { unfold var in *.
      rewrite (set_lists_length_eq _ _ _ _ Hset1). eapply Forall2_length; eauto. }
    destruct (set_lists_length3 (M.set f' (CTag (ω c') l' (CVfun f' ρ2' xs' e)) ρ2') xs' vs2 Hlen)
      as [ρ4 Hset2].
    assert (HVs' : Forall2 (V θ ω (i - (i - i))) vs1 vs2)
      by (eapply V_mono_Forall; [exact HVs | lia]).
    pose proof (An.cescaped_env_get_list (G_cescaped_env _ _ HG) _ _ Hxs Hgl1) as Hesc_args.

    destruct Hcall as [[-> [Hbind_params ->]] | [Hneqc [Hfesc [Hlelim [Hesc_args' [_ ->]]]]]].
    - (* internal call *)
      assert (Heqw : w2 = w)
        by exact (web_map_edge_eq (w_fun_ext (length xs)) Hω Hint Hin
                    (fun Hneq => False_ind _ (Hneq eq_refl)) Hw2 Hw Hk2 Hk).
      subst w2.

      (* the callee is exposed, hence so are its parameters, bound in the entry context *)
      assert (Hexvs2 : w \in Exposed -> Forall to_exposed vs2).
      { intros Hwx.
        destruct (Hω c) as [_ Hexp].
        eapply (V_exposed_Forall_cbinding θ ω Hω);
          [ exact HVs | exact Hesc_args | exact Hbind_params | ].
        intros y Hy av Hav.
        eapply AExp_param; [exact Hctx | exact Hsite | | exact Hy | ].
        - apply (Hexp _ _ Hw2); exact Hwx.
        - unfold An.aeval; rewrite (An.abenv_get_set_list_In _ _ _ _ Hy); exact Hav. }

      pose proof (HVb δ i c l vs1 vs2 ρ3 ρ4 (le_n i) HVs' Hset1 Hset2 Hsite Hctx
                    (fun Hneq => False_ind _ (Hneq eq_refl)) Hesc_args Hbind_params Hexvs2) as HE.
      rewrite Nat.eqb_refl in HE.
      destruct (HE j (An.CRes v) I1 ltac:(lia) Hrun1) as [j2 [r2 [Hrun2 HR]]].
      destruct r2 as [| v2]; [exact (False_ind _ HR) |].
      change (V θ ω (i - (i - i) - j) v v2) in HR.

      exists ρ2', vs2, ρ4, j2, v2.
      split; [exact Hget2 |].
      split; [exact Hgl2 |].
      split; [exact Hset2 |].
      split; [exact Hw2 |].
      split; [exact Hrun2 |].
      split.
      + intros Hwx; split; [exact (Hexvs2 Hwx) | exact (cbstep_fuel_exposed_to_exposed Hwx Hrun2)].
      + eapply V_mono; [exact HR | lia].

    - (* foreign call: the callee's unit sees its escaped closure eliminated *)
      assert (Heqw : w2 = w)
        by exact (web_map_edge_eq (w_fun_ext (length xs)) Hω Hint Hin
                    (fun _ => Hlelim) Hw2 Hw Hk2 Hk).
      subst w2.

      (* the parameters belong to the callee's unit: its closure has escaped,
         so by `escapes_ok` every parameter holds `AVtop` at the entry context *)
      assert (Hbind_params :
                Forall2 (fun x v => An.cbinding c' (θ c') x (acalls_of c' (push (c, l) δ)) v) xs' vs1).
      { destruct (Hescθ c') as [_ [Hesc_ok _]].
        destruct (Hesc_ok _ _ _ _ _ Hfesc (acalls_of c' (push (c, l) δ))) as [_ [_ [Hparams _]]].
        eapply (An.cbinding_handover_list (not_eq_sym Hneqc));
          [ exact (An.wf_cenv_get_list (G_wf_cenv_l _ _ HG) _ _ Hgl1)
          | exact Hesc_args
          | exact Hparams
          | exact Hset1 ]. }
      (* the arguments escape, hence are exposed *)
      pose proof (V_exposed_Forall_escaped θ ω Hω Hneqc HVs Hesc_args Hesc_args') as Hexvs2.

      pose proof (HVb δ i c l vs1 vs2 ρ3 ρ4 (le_n i) HVs' Hset1 Hset2 Hsite Hctx
                    (fun _ => Hfesc) Hesc_args' Hbind_params (fun _ => Hexvs2)) as HE.
      rewrite (proj2 (Nat.eqb_neq c' c) (not_eq_sym Hneqc)) in HE.
      destruct (HE j (An.CRes v) I1 ltac:(lia) Hrun1) as [j2 [r2 [Hrun2 HR]]].
      destruct r2 as [| v2]; [exact (False_ind _ HR) |].
      change (V θ ω (i - (i - i) - j) v v2) in HR.

      exists ρ2', vs2, ρ4, j2, v2.
      split; [exact Hget2 |].
      split; [exact Hgl2 |].
      split; [exact Hset2 |].
      split; [exact Hw2 |].
      split; [exact Hrun2 |].
      split.
      + intros Hwx; split; [exact Hexvs2 | exact (cbstep_fuel_exposed_to_exposed Hwx Hrun2)].
      + eapply V_mono; [exact HR | lia].
  Qed.

  Lemma app_compat A Γ W w xs f l c :
    W ! l = Some w ->
    (w \in Exposed -> w = w_fun_ext (length xs)) ->
    (f \in Γ) ->
    (FromList xs \subset Γ) ->
    well_annotated A c W Γ (Eapp f l xs).
  Proof.
    unfold well_annotated, E, E'.
    intros Hw Hk Hf Hxs θ bdr δ β Rs ω ex Heqθ Hescθ Hbdr Hω HW Hex i ρ1 ρ2 HG j1 r1 I1 Hj1 Hstep.
    subst A W.
    destruct r1 as [| v1].
    - exists 0, COOT; split; [apply CbstepF_OOT | exact I].
    - destruct (An.cbstep_fuel_inv Hstep) as [[_ [Heq _]] | [n1 [-> [Hb [_ [Hint [Hok _]]]]]]];
        [discriminate Heq |].
      destruct (An.cbstep_app_Res_inv Hb)
        as [A' [c' [l' [f' [β' [ρ1' [xs' [e [vs1 [ρ3 [I2 [bdr'
             [Hget1 [Hgl1 [Hset1 [-> [Hrun1 Hcall]]]]]]]]]]]]]]]]].
      destruct i as [| i]; [lia |].
      assert (Hn1 : n1 <= i) by lia.
      assert (Hin : ((c', l'), (c, l)) \in (((c', l'), (c, l)) |: I2))
        by (apply Union_introl; constructor).

      (* the call, whose result is the result *)
      destruct (call_compat Hω Hescθ HG Hf Hxs Hw Hk Hint Hin Hget1 Hgl1 Hset1 Hrun1 Hcall Hn1)
        as [ρ2' [vs2 [ρ4 [j2 [v2 [Hget2 [Hgl2 [Hset2 [Hw' [Hrun2 [Hexp HVv]]]]]]]]]]].
      exists (S j2), (CRes v2); split.
      + apply CbstepF_Step.
        * eapply Cbstep_app;
            [ exact Hget2 | exact Hgl2 | exact Hset2 | exact Hw | exact Hw' | | exact Hrun2 ].
          intros Hwx; destruct (Hexp Hwx) as [Hvs Hv].
          split; [exact Hvs | constructor; exact Hv].
        * (* the result flows into `Rs`, whose labels are all exposed *)
          destruct ex; [| exact I].
          constructor.
          destruct Hok as [Hesc_v Hfl_v].
          exact (V_exposed θ ω Hω HVv Hesc_v Hfl_v Hex).
      + change (V θ ω (S i - S n1) v1 v2).
        eapply V_mono; [exact HVv | lia].
  Qed.

  Lemma fundamental_property {A c W Γ e}:
    web_map_well_scoped W Γ e ->
    well_annotated A c W Γ e.
  Proof.
    intros H.
    induction H; intros.
    - eapply ret_compat; eauto.
    - match goal with
      | [Hws : web_map_well_scoped _ (FromList _ :|: _) _ |- _] =>
          destruct (proj1 (web_map_well_scoped_inv _ _ _) Hws) as [Hlab [Hscope _]]
      end.
      eapply fun_compat; eauto.
      eapply well_scoped_inv; eauto.
    - eapply app_compat; eauto.
    - admit.
    - admit.
    - admit.
    - admit.
    - admit.
  Admitted.

End Compat.
