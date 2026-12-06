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

  Definition E' (P : nat -> An.clval -> clval -> Prop) (A : An.analysis_result) (c : color) (bdr : bool) (Rs : An.avals) (W : web_map) (ex : bool) (i : nat) (δ : calls) (β2 : abenv) (ρ1 : An.cenv) (ρ2 : cenv) (e : exp) : Prop :=
    forall j1 r1 I1,
      j1 <= i ->
      An.cbstep_fuel A c bdr δ β2 ρ1 e j1 Rs r1 I1 ->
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
                  forall (bdr : bool) (δ : calls) j c vs1 vs2 ρ3 ρ4,
                    j <= i0 ->
                    Forall2 (V (i0 - (i0 - j))) vs1 vs2 ->
                    set_lists xs1 vs1 (M.set f1 (An.CTag A1 c1 l1 (An.CVfun f1 β1 ρ1 xs1 e1)) ρ1) = Some ρ3 ->
                    set_lists xs2 vs2 (M.set f2 (CTag W2 l2 (CVfun f2 ρ2 xs2 e2)) ρ2) = Some ρ4 ->

                    (* construct new concrete and abstract callee context with respect to [c2] *)
                    let δ' := push (c, l1) δ in
                    let δ_hat := acalls_of c1 δ' in

                    (* Invariants for the closure itself *)
                    (* 1. the closure is recorded *)
                    (An.AVfun l1 f1 β1 xs1 e1 \in An.ai_env A1 (f1, δ_hat)) ->

                    (* 2. the abstract callee context is recorded *)
                    (δ_hat \in ai_ctx A1 l2) ->

                    (* 3. closures that may cross the program boundary *)
                    (if bdr then An.AVfun l1 f1 β1 xs1 e1 \in An.ai_esc A1 else True) ->

                    (* Invariants for the arguments *)
                    (* 1. invariants for escaped values and variable bindings *)
                    Forall (An.cescaped c1) vs1 ->
                    Forall2 (fun x v => An.cbinding c1 A1 x δ_hat v) xs1 vs1 ->

                    (* TODO: move above *)
                    (* 2. invariants for foreign call: the closure has escaped its unit *)
                    (c1 <> c -> AVfun l1 f1 β1 xs1 e1 \in ai_esc A1) ->

                    (* 3. exposed closure: the arguments are exposed *)
                    (w2 \in Exposed -> Forall to_exposed vs2) ->

                    E' V A1 c1 bdr (An.ai_ret A1 (l1, δ_hat)) W2 (exposedb w2) (i0 - (i0 - j)) δ' (abenv_set_list xs1 δ_hat (M.set f1 δ_hat β1)) ρ3 ρ4 e1
              end

        | _, _ => False
        end
    end.

  Definition R := (R' V).

  Definition E := (E' V).
