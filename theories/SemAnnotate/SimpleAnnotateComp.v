From Coq Require Import ZArith.ZArith Sets.Ensembles Lists.List.
From compcert.lib Require Export Maps.
From CertiCoq.LambdaANF Require Import Ensembles_util map_util set_util List_util tactics.
From CertiCoq.Libraries Require Import maps_util.
Import ListNotations.
Require Import Lia.
From Hammer Require Import Hammer Tactics Reflect.

From Common Require Import Util RelComp.
From SemAnnotate Require Import LabeledANF WebAssignANF AnnotateComp.
From SemAnnotate Require SimpleCFA SimpleWebAssign.

(* 0CFA Annotator *)
(* The analysis (`SimpleCFA`) followed by the web assignment (`SimpleWebAssign`), as one
   component of the pipeline. *)
Module Annotate <: ANNOTATE_COMP.

  Module An := SimpleCFA.
  Module Aw := SimpleWebAssign.

  Definition ctx : Type := An.analysis_context * web_map_context.

  Definition trans_correct_top : LabeledANF.exp -> cexp -> Prop :=
    Cross An.trans_correct_top Aw.trans_correct_top.

  Definition V (c : ctx) : LabeledANF.wval -> clval -> Prop :=
    Cross (fun v1 v2 => forall k, An.V_top (fst c) k v1 v2)
      (fun v1 v2 => forall k, Aw.V_top (fst c) (snd c) k v1 v2).

  Definition R (c : ctx) : LabeledANF.res -> cres -> Prop :=
    Cross (fun r1 r2 => forall k, An.R_top (fst c) k r1 r2)
      (fun r1 r2 => forall k, Aw.R_top (fst c) (snd c) k r1 r2).

  Definition G (c : ctx) (Γ1 : vars) : LabeledANF.env -> cenv -> Prop :=
    Cross (fun ρ1 ρ2 => forall k, An.G_top (fst c) k Γ1 ρ1 ρ2)
      (fun ρ1 ρ2 => forall k, Aw.G_top (fst c) (snd c) k Γ1 ρ1 ρ2).

  Definition val_ref : LabeledANF.wval -> clval -> Prop :=
    Cross An.val_ref Aw.val_ref.

  Lemma trans_correct_top_subset e1 e2 :
    trans_correct_top e1 e2 ->
    occurs_free_top e2 \subset LabeledANF.occurs_free e1.
  Proof.
    intros [ce [Ha Hw]].
    eapply Included_trans;
      [eapply Aw.trans_correct_top_subset; exact Hw
      | eapply An.trans_correct_top_subset; exact Ha].
  Qed.

  Lemma R_res_inv_l c v1 r2 :
    R c (LabeledANF.Res v1) r2 ->
    exists v2, r2 = CRes v2 /\ V c v1 v2.
  Proof.
    intros [r3 [HA HW]].
    destruct r3 as [| v3]; [destruct (HA 0) |].
    destruct r2 as [| v2]; [destruct (HW 0) |].
    exists v2; split; [reflexivity |].
    exists v3; split; [exact HA | exact HW].
  Qed.

  Lemma G_subset c Γ1 Γ2 ρ1 ρ2 :
    G c Γ1 ρ1 ρ2 ->
    Γ2 \subset Γ1 ->
    G c Γ2 ρ1 ρ2.
  Proof.
    intros [ρ3 [HA HW]] Hsub.
    exists ρ3; split; intros k;
      [eapply An.G_top_subset | eapply Aw.G_top_subset]; eauto.
  Qed.

  (* The empty environments are related when there are no free variables. *)
  Lemma G_empty c Γ :
    Γ \subset (Empty_set _) ->
    G c Γ (M.empty _) (M.empty _).
  Proof.
    intros Hclosed.
    exists (M.empty _); split.
    { intros k; split; [| split].
      - constructor.
        + intros x v Hget; rewrite M.gempty in Hget; discriminate.
        + intros x Hx; apply Hclosed in Hx; inv Hx.
      - constructor; intros x v Hget; rewrite M.gempty in Hget; discriminate.
      - intros x Hx; apply Hclosed in Hx; inv Hx. }
    intros k; split; [| split].
    - constructor; intros x v Hget; rewrite M.gempty in Hget; discriminate.
    - constructor; intros x v Hget; rewrite M.gempty in Hget; discriminate.
    - intros x Hx; apply Hclosed in Hx; inv Hx.
  Qed.

  (* The coloring, `θ` and `ω` are produced by the adequacy of the web
     assignment, and the analysis is then run at the same `θ`. *)
  Lemma adequacy e we :
    trans_correct_top e we ->
    exists c,
      forall ρ1 ρ2,
        G c (LabeledANF.occurs_free e) ρ1 ρ2 ->
        forall j1 r1,
          LabeledANF.bstep_fuel ρ1 e j1 r1 ->
          exists j2 r2,
            cbstep_top_fuel ρ2 we j2 r2 /\
              R c r1 r2.
  Proof.
    intros [ce [Ha Hw]].
    destruct (Aw.adequacy2 ce we Hw)
      as [θ [ω [cce [c1 [c2 [Hcol [Hθ [Hesc [Hωof [Hω HAw]]]]]]]]]].
    exists (θ, ω).
    intros ρ1 ρ2 [ρ' [HGa HGw]] j1 r1 Hstep.

    (* the analysis *)
    destruct (An.adequacy e ce Ha θ cce c1 c2 Hcol Hθ Hesc ρ1 ρ' HGa j1 r1 Hstep)
      as [j2 [r2 [I2 [Hstep2 HRa]]]].

    (* the web assignment, on the free variables of the analysed program *)
    assert (HGw' : forall k, Aw.G_top θ ω k (An.occurs_free_top ce) ρ' ρ2).
    { intros k.
      eapply Aw.G_top_subset; [exact (HGw k) |].
      eapply An.trans_correct_top_subset; exact Ha. }
    destruct (HAw ρ' ρ2 HGw' j2 r2 I2 Hstep2) as [j3 [r3 [Hstep3 HRw]]].

    exists j3, r3; split; [exact Hstep3 |].
    exists r2; split; [exact HRa | exact HRw].
  Qed.

  Lemma V_val_ref c v1 v2 :
    V c v1 v2 ->
    val_ref v1 v2.
  Proof.
    intros [v3 [HA HW]].
    exists v3; split; [exact (An.V_top_val_ref HA) | exact (Aw.V_top_val_ref HW)].
  Qed.

  Lemma preserves_linking f x e1 e2 e1' e2' :
    f <> x ->
    ~ (f \in LabeledANF.occurs_free e1) ->
    ~ (f \in LabeledANF.occurs_free e2) ->
    trans_correct_top e1 e1' ->
    trans_correct_top e2 e2' ->
    trans_correct_top (LabeledANF.link f x e1 e2) (clink x e1' e2').
  Proof.
    intros Hfx Hf1 Hf2 [ce1 [Ha1 Hw1]] [ce2 [Ha2 Hw2]].
    exists (An.clink x ce1 ce2); split.
    - eapply An.preserves_linking; eauto.
    - eapply Aw.preserves_linking; eauto.
  Qed.

End Annotate.
