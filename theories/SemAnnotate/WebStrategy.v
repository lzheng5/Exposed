From Coq Require Import ZArith.ZArith Sets.Ensembles Lists.List.
From compcert.lib Require Export Maps.
From CertiCoq.LambdaANF Require Import Ensembles_util map_util set_util List_util tactics.
From CertiCoq.Libraries Require Import maps_util.
Import ListNotations.
Require Import Lia.
From Hammer Require Import Hammer Tactics Reflect.

From Common Require Import Util.
From SemAnnotate Require Import LabeledANF CFABase WebAssignANF.
From LambdaWeb Require Import Base.

(* Web Strategies and Kinded Web Maps *)
(* The parts of web assignment shared by every CFA (e.g., `SimpleWebAssign.v`
   and `kCFAWebAssign.v`):
   - `WebMapKinded`: kinded and well-scoped web maps, which only depend on the
     exposed web of each kind of label;
   - `WEB_STRATEGY` and its instances, which only depend on the analysis
     through its predicted interactions and its exposed labels
     (`ANALYSIS_WEB`). *)

(* --------------------------------------------------------------- *)
(* Exposed Webs                                                    *)
(* --------------------------------------------------------------- *)

(* The exposed web of each kind of label: closures and call sites by arity,
   constructors and their eliminations all alike.  Exposed webs must be
   agreed on by separately compiled units, so they may only depend on what
   both ends of an interaction know. *)
Module Type EXPOSED_WEBS.

  (* the exposed web of closures and call sites of the given arity *)
  Parameter w_fun_ext : nat -> web.

  (* the exposed web of constructors and their eliminations *)
  Parameter w_con_ext : web.

End EXPOSED_WEBS.

Module WebMapKinded (E : EXPOSED_WEBS).

Import E.

(* If the label `l` is exposed in `W`, its web is `wk`. *)
Definition exposed_as (W : web_map) (l : label) (wk : web) : Prop :=
  forall w, W ! l = Some w -> (w \in Exposed) -> w = wk.

Lemma exposed_as_intro {W l w wk} :
  W ! l = Some w ->
  (w \in Exposed -> w = wk) ->
  exposed_as W l wk.
Proof. intros Hw Hk w' Hw' Hx. rewrite Hw in Hw'; inv Hw'. exact (Hk Hx). Qed.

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

End WebMapKinded.

(* --------------------------------------------------------------- *)
(* Web Strategies                                                  *)
(* --------------------------------------------------------------- *)

(* What a web strategy needs to know about an analysis: its predicted
   interactions, and which webs are consistent with its exposed labels.  The
   latter must be closed under interactions: if the elimination end of a
   predicted interaction is exposed, so is the introduction end. *)
Module Type ANALYSIS_WEB.

  Parameter analysis_result : Type.

  Parameter ai_int : analysis_result -> ainteractions.

  (* exposed webs are consistent with the exposed labels of the analysis *)
  Parameter web_map_exposed : web_map -> analysis_result -> Prop.

  Parameter web_map_exposed_int_r :
    forall W A l1 l2 w1 w2,
      web_map_exposed W A ->
      ((l1, l2) \in ai_int A) ->
      W ! l1 = Some w1 ->
      W ! l2 = Some w2 ->
      (w2 \in Exposed) ->
      (w1 \in Exposed).

End ANALYSIS_WEB.

(* A web strategy fixes
   - which internal webs a valid web map may use (`web_map_internal`): all the
     proof needs is that the two internal ends of a predicted interaction
     share a web;
   - which exposed web each kind of label gets (`EXPOSED_WEBS`). *)
Module Type WEB_STRATEGY (X : ANALYSIS_WEB).

  Include EXPOSED_WEBS.

  (* internal web assignment constraints *)
  Parameter web_map_internal : web_map -> X.analysis_result -> Prop.

  (* the internal ends of a predicted interaction share a web *)
  Parameter web_map_internal_interact_eq :
    forall W A l1 l2 w1 w2,
      web_map_internal W A ->
      X.web_map_exposed W A ->
      ((l1, l2) \in X.ai_int A) ->
      W ! l1 = Some w1 ->
      W ! l2 = Some w2 ->
      ~ (w1 \in Exposed) ->
      w1 = w2.

  (* units that do not exist have no labels *)
  Parameter web_map_internal_empty : forall A, web_map_internal (M.empty web) A.

End WEB_STRATEGY.

(* 1. One internal web and one exposed web *)
Module SimpleStrategy (X : ANALYSIS_WEB) <: WEB_STRATEGY X.

  Parameter w_int : web.
  Parameter w_int_internal : ~ (w_int \in Exposed).

  Parameter w_ext : web.
  Parameter w_ext_exposed : w_ext \in Exposed.

  Definition web_map_internal (W : web_map) (A : X.analysis_result) : Prop :=
    forall l w,
      W ! l = Some w ->
      (~ w \in Exposed) ->
      w = w_int.

  (* both ends are internal, as exposed labels are closed under interactions,
     hence both are `w_int` *)
  Lemma web_map_internal_interact_eq :
    forall W A l1 l2 w1 w2,
      web_map_internal W A ->
      X.web_map_exposed W A ->
      ((l1, l2) \in X.ai_int A) ->
      W ! l1 = Some w1 ->
      W ! l2 = Some w2 ->
      ~ (w1 \in Exposed) ->
      w1 = w2.
  Proof.
    intros W A l1 l2 w1 w2 Hok Hexp Hint Hw1 Hw2 Hn1.
    assert (Hn2 : ~ (w2 \in Exposed))
      by (intros Hx; apply Hn1; exact (X.web_map_exposed_int_r _ _ _ _ _ _ Hexp Hint Hw1 Hw2 Hx)).
    rewrite (Hok _ _ Hw1 Hn1), (Hok _ _ Hw2 Hn2); reflexivity.
  Qed.

  Lemma web_map_internal_empty : forall A, web_map_internal (M.empty web) A.
  Proof. intros A l w Hget. rewrite M.gempty in Hget. discriminate. Qed.

  Definition w_fun_ext (n : nat) : web := w_ext.
  Definition w_con_ext : web := w_ext.

End SimpleStrategy.

(* Internal webs by equivalence classes: the two internal ends of every
   predicted interaction share a web.  A web map built from the classes of
   the (internal) interactions satisfies it; nothing more is needed. *)
Definition internal_web_map_respects_int (W : web_map) (AI : ainteractions) : Prop :=
  forall l1 l2 w1 w2,
    ((l1, l2) \in AI) ->
    W ! l1 = Some w1 ->
    W ! l2 = Some w2 ->
    ~ (w1 \in Exposed) ->
    w1 = w2.

(* 2. Internal webs by equivalence classes, one exposed web *)
Module EquivStrategy (X : ANALYSIS_WEB) <: WEB_STRATEGY X.

  Parameter w_ext : web.
  Parameter w_ext_exposed : w_ext \in Exposed.

  Definition web_map_internal (W : web_map) (A : X.analysis_result) : Prop :=
    internal_web_map_respects_int W (X.ai_int A).

  Lemma web_map_internal_interact_eq :
    forall W A l1 l2 w1 w2,
      web_map_internal W A ->
      X.web_map_exposed W A ->
      ((l1, l2) \in X.ai_int A) ->
      W ! l1 = Some w1 ->
      W ! l2 = Some w2 ->
      ~ (w1 \in Exposed) ->
      w1 = w2.
  Proof. intros W A l1 l2 w1 w2 Hok _; exact (Hok l1 l2 w1 w2). Qed.

  Lemma web_map_internal_empty : forall A, web_map_internal (M.empty web) A.
  Proof. intros A l1 l2 w1 w2 _ Hget; rewrite M.gempty in Hget; discriminate. Qed.

  Definition w_fun_ext (n : nat) : web := w_ext.
  Definition w_con_ext : web := w_ext.

End EquivStrategy.

(* 3. Internal webs by equivalence classes, exposed webs by kind: one per
   closure arity, and one for constructors.

   Only the internal webs depend on `ai_int`.  The analysis is untyped, and
   `acheck` only bounds `ai_int` from below, so `ai_int` may contain edges
   that never happen, e.g. from a constructor to a call site, or from a
   closure to a call site of another arity.  Requiring every predicted edge
   to join equal webs would then force `w_con_ext = w_fun_ext n`, or
   `w_fun_ext n = w_fun_ext m`, at an edge whose ends are both exposed.

   This is why `web_map_internal_interact_eq` only constrains ends that are
   not exposed (merging internal webs across kinds is harmless), while the
   exposed web of a label is fixed by its own syntactic kind
   (`web_map_kinded`).  Two exposed webs are only ever equated by
   `web_map_edge_eq`, and only at an interaction that actually happens, which
   the checking semantics makes kind-uniform: a call meets a closure of its
   own arity (`set_lists` succeeds), and a projection or case meets a
   constructor.  A dead edge is never collected, so it never constrains the
   exposed webs.  The exposed webs need not be distinct either: sharing an
   id is sound, since webs are only compared at actual interactions. *)
Module EquivArityStrategy (X : ANALYSIS_WEB) <: WEB_STRATEGY X.

  Definition web_map_internal (W : web_map) (A : X.analysis_result) : Prop :=
    internal_web_map_respects_int W (X.ai_int A).

  Lemma web_map_internal_interact_eq :
    forall W A l1 l2 w1 w2,
      web_map_internal W A ->
      X.web_map_exposed W A ->
      ((l1, l2) \in X.ai_int A) ->
      W ! l1 = Some w1 ->
      W ! l2 = Some w2 ->
      ~ (w1 \in Exposed) ->
      w1 = w2.
  Proof. intros W A l1 l2 w1 w2 Hok _; exact (Hok l1 l2 w1 w2). Qed.

  Lemma web_map_internal_empty : forall A, web_map_internal (M.empty web) A.
  Proof. intros A l1 l2 w1 w2 _ Hget; rewrite M.gempty in Hget; discriminate. Qed.

  Parameter w_fun_ext : nat -> web.
  Parameter w_con_ext : web.

End EquivArityStrategy.
