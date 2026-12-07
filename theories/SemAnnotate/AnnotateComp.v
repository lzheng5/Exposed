From Coq Require Import ZArith.ZArith Sets.Ensembles Lists.List.
From compcert.lib Require Export Maps.
From CertiCoq.LambdaANF Require Import Ensembles_util map_util set_util List_util tactics.
From CertiCoq.Libraries Require Import maps_util.
Import ListNotations.
Require Import Lia.
From Hammer Require Import Hammer Tactics Reflect.

From Common Require Import Util RelComp.
From SemAnnotate Require Import LabeledANF WebAssignANF.

(* The Annotator of the Pipeline *)

(* The middle of the pipeline: a control-flow analysis of the labeled program
   (`LabeledANF`), followed by the web assignment it justifies
   (`WebAssignANF`).  Each analysis (0CFA in `SimpleCFA` + `SimpleWebAssign`,
   kCFA in `kCFA` + `kCFAWebAssign`) composes its two steps into an annotator
   of this signature (`SimpleAnnotateComp`, `kCFAAnnotateComp`), and `Comp` composes the
   rest of the pipeline around any such annotator.

   The intermediate, analysis-specific objects (analysis results, colored
   programs and values) are hidden inside the annotator; only its two ends
   are visible.  The relations are indexed by a context `ctx`, which for both
   analyses pairs the analysis context `θ` with the web map context `ω`. *)
Module Type ANNOTATE_COMP.

  Parameter ctx : Type.

  Parameter trans_correct_top : LabeledANF.exp -> WebAssignANF.cexp -> Prop.

  Parameter V : ctx -> LabeledANF.wval -> WebAssignANF.clval -> Prop.
  Parameter R : ctx -> LabeledANF.res -> WebAssignANF.cres -> Prop.
  Parameter G : ctx -> vars -> LabeledANF.env -> WebAssignANF.cenv -> Prop.

  Parameter val_ref : LabeledANF.wval -> WebAssignANF.clval -> Prop.

  Axiom trans_correct_top_subset :
    forall e1 e2,
      trans_correct_top e1 e2 ->
      WebAssignANF.occurs_free_top e2 \subset LabeledANF.occurs_free e1.

  Axiom R_res_inv_l :
    forall c v1 r2,
      R c (LabeledANF.Res v1) r2 ->
      exists v2, r2 = WebAssignANF.CRes v2 /\ V c v1 v2.

  Axiom G_subset :
    forall c Γ1 Γ2 ρ1 ρ2,
      G c Γ1 ρ1 ρ2 ->
      Γ2 \subset Γ1 ->
      G c Γ2 ρ1 ρ2.

  Axiom G_empty :
    forall c Γ,
      Γ \subset (Empty_set _) ->
      G c Γ (M.empty _) (M.empty _).

  Axiom adequacy :
    forall e we,
      trans_correct_top e we ->
      exists c,
        forall ρ1 ρ2,
          G c (LabeledANF.occurs_free e) ρ1 ρ2 ->
          forall j1 r1,
            LabeledANF.bstep_fuel ρ1 e j1 r1 ->
            exists j2 r2,
              WebAssignANF.cbstep_top_fuel ρ2 we j2 r2 /\
              R c r1 r2.

  Axiom V_val_ref :
    forall c v1 v2,
      V c v1 v2 ->
      val_ref v1 v2.

  Axiom preserves_linking :
    forall f x e1 e2 e1' e2',
      f <> x ->
      ~ (f \in LabeledANF.occurs_free e1) ->
      ~ (f \in LabeledANF.occurs_free e2) ->
      trans_correct_top e1 e1' ->
      trans_correct_top e2 e2' ->
      trans_correct_top (LabeledANF.link f x e1 e2) (WebAssignANF.clink x e1' e2').

End ANNOTATE_COMP.
