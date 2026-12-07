From Coq Require Import ZArith.ZArith Sets.Ensembles Lists.List.
From compcert.lib Require Export Maps.
From CertiCoq.LambdaANF Require Import Ensembles_util map_util set_util List_util tactics.
From CertiCoq.Libraries Require Import maps_util.
Import ListNotations.
Require Import Lia.
From Hammer Require Import Hammer Tactics Reflect.

From Common Require Import Util RelComp.
From LambdaANF Require Import ANF.
From SemAnnotate Require Import LabeledANF Label WebAssignANF Rewrite AnnotateComp.
From SemAnnotate Require SimpleAnnotateComp kCFAAnnotateComp.
From LambdaWeb Require Import ANF.

(* Compositionality of The Analysis Pipeline *)

Module AS := LambdaANF.ANF.
Module L := Label.
Module AL := LabeledANF.
Module R := Rewrite.
Module AT := LambdaWeb.ANF.

(* The pipeline, parameterized by its annotator `C` (an analysis followed
   by the web assignment it justifies, see `AnnotateComp`):

     LambdaANF --L--> LabeledANF --C--> WebAssignANF --R--> LambdaWeb *)
Module Pipeline (C : ANNOTATE_COMP).

Section Comp.

  Definition trans_correct_top := Cross L.trans_correct_top
                                    (Cross C.trans_correct_top
                                       R.trans_correct_top).

  (* The relations are parameterized by the context `c` of the annotator
     (the analysis context and the web map context), as the middle of the
     pipeline works on colored objects. *)
  Definition V c :=
    Cross (fun v1 v2 => forall k, L.V k v1 v2)
      (Cross (C.V c)
         (fun v1 v2 => forall k, R.V_top k v1 v2)).

  Definition R c :=
    Cross (fun r1 r2 => forall k, L.R k r1 r2)
      (Cross (C.R c)
         (fun r1 r2 => forall k, R.R_top k r1 r2)).

  Definition G c Γ1 :=
    Cross (fun ρ1 ρ2 => forall k, L.G k Γ1 ρ1 ρ2)
      (Cross (C.G c Γ1)
         (fun ρ1 ρ2 => forall k, R.G_top k Γ1 ρ1 ρ2)).

  Lemma V_wf_val_r c v1 v2:
    V c v1 v2 ->
    AT.wf_val v2.
  Proof.
    unfold V, Cross.
    intros [v3 [_ [v4 [_ HR]]]].
    exact (R.V_top_wf_val_r (HR 0)).
  Qed.

  Lemma V_exposed_r c v1 v2:
    V c v1 v2 ->
    exposed v2.
  Proof.
    unfold V, Cross.
    intros [v3 [_ [v4 [_ HR]]]].
    exact (R.V_top_exposed_r (HR 0)).
  Qed.

  Lemma R_V c v1 v2:
    R c (AS.Res v1) (AT.Res v2) ->
    V c v1 v2.
  Proof.
    unfold R, V, Cross.
    intros [r3 [HL [r4 [HC HR]]]].
    destruct r3 as [| v3]; [destruct (HL 0) |].
    destruct (C.R_res_inv_l _ _ _ HC) as [v4 [-> HV]].
    exists v3; split; [exact HL |].
    exists v4; split; [exact HV | exact HR].
  Qed.

  Lemma R_res_inv_l c v1 r2 :
    R c (AS.Res v1) r2 ->
    exists v2, r2 = AT.Res v2 /\ V c v1 v2.
  Proof.
    intros H.
    pose proof H as [r3 [HL [r4 [HC HR]]]].
    destruct r3 as [| v3]; [destruct (HL 0) |].
    destruct (C.R_res_inv_l _ _ _ HC) as [v4 [-> _]].
    destruct r2 as [| v2]; [destruct (HR 0) |].
    exists v2; split; [reflexivity | apply R_V; exact H].
  Qed.

  Lemma G_wf_env_r {c Γ1 ρ1 ρ2} :
    G c Γ1 ρ1 ρ2 ->
    AT.wf_env ρ2.
  Proof.
    unfold G, Cross.
    intros [ρ3 [_ [ρ4 [_ HR]]]].
    exact (R.G_top_wf_env_r _ _ _ _ (HR 0)).
  Qed.

  Lemma G_subset c Γ1 Γ2 ρ1 ρ2 :
    G c Γ1 ρ1 ρ2 ->
    Γ2 \subset Γ1 ->
    G c Γ2 ρ1 ρ2.
  Proof.
    unfold G, Cross.
    intros [ρ3 [HL [ρ4 [HC HR]]]] Hsub.
    exists ρ3; split; [intros k; eapply L.G_subset; eauto |].
    exists ρ4; split; [eapply C.G_subset; eauto |].
    intros k; eapply R.G_top_subset; eauto.
  Qed.

  (* The empty environments are related along the pipeline when there are no
     free variables. *)
  Lemma G_empty c Γ :
    Γ \subset (Empty_set _) ->
    G c Γ (M.empty _) (M.empty _).
  Proof.
    intros Hclosed.
    unfold G, Cross.
    exists (M.empty _); split.
    { intros k x Hx; apply Hclosed in Hx; inv Hx. }
    exists (M.empty _); split; [apply C.G_empty; exact Hclosed |].
    intros k; split; [| split].
    - constructor; intros x v Hget; rewrite M.gempty in Hget; discriminate.
    - constructor; intros x v Hget; rewrite M.gempty in Hget; discriminate.
    - intros x Hx; apply Hclosed in Hx; inv Hx.
  Qed.

  Lemma trans_correct_top_subset e1 e2 :
    trans_correct_top e1 e2 ->
    AT.occurs_free e2 \subset AS.occurs_free e1.
  Proof.
    unfold trans_correct_top, Cross.
    intros [e3 [HL [e4 [HC HR]]]].
    eapply Included_trans; [apply (proj1 HR) |].
    eapply Included_trans; [exact (C.trans_correct_top_subset _ _ HC) | apply (proj1 HL)].
  Qed.

End Comp.

Section Adequacy.

  (* Adequacy *)
  Theorem adequacy e we :
    trans_correct_top e we ->
    exists c,
        forall ρ1 ρ2,
          G c (AS.occurs_free e) ρ1 ρ2 ->
          forall j1 r1,
            AS.bstep_fuel ρ1 e j1 r1 ->
            exists j2 r2,
              AT.bstep_fuel true ρ2 we j2 r2 /\
                R c r1 r2.
  Proof.
    unfold trans_correct_top, G, R, Cross.
    intros [e3 [HL1 [e4 [HC1 HR1]]]].
    destruct (C.adequacy e3 e4 HC1) as [c HC].
    exists c.

    intros ρ1 ρ2 [ρ1' [HGL [ρ2' [HGC HGR]]]] j1 r1 Hstep.
    edestruct (L.adequacy e e3) as [j1' [r1' [HLstep HRL]]]; eauto.

    (* the annotator, on the free variables of the labeled program *)
    assert (HGC' : C.G c (AL.occurs_free e3) ρ1' ρ2').
    { eapply C.G_subset; [exact HGC |].
      eapply L.trans_correct_top_subset; eauto. }
    destruct (HC ρ1' ρ2' HGC' j1' r1' HLstep) as [j2' [r2' [HCstep HRC]]].

    (* the rewriting, on the free variables of the web-annotated program *)
    edestruct (R.adequacy e4 we) with (ρ1 := ρ2') (ρ2 := ρ2) as [j3' [r3' [HRstep HRR]]]; eauto.
    { intros k.
      eapply R.G_top_subset; eauto.
      eapply Included_trans.
      - exact (C.trans_correct_top_subset _ _ HC1).
      - eapply L.trans_correct_top_subset; eauto. }

    exists j3', r3'; split; eauto.
  Qed.

  Theorem adequacy_closed e we :
    trans_correct_top e we ->
    AS.occurs_free e \subset (Empty_set _) ->
    exists c,
        forall j1 r1,
          AS.bstep_fuel (M.empty _) e j1 r1 ->
          exists j2 r2,
            AT.bstep_fuel true (M.empty _) we j2 r2 /\
              R c r1 r2.
  Proof.
    intros Htc Hclosed.
    destruct (adequacy e we Htc) as [c Hrun].
    exists c.

    intros j1 r1 Hstep.
    eapply Hrun; [| exact Hstep].
    apply G_empty; exact Hclosed.
  Qed.

End Adequacy.

Section BehaviorRefinement.

  (* Behavioral Refinement *)
  Definition val_ref := Cross L.val_ref
                          (Cross C.val_ref
                             R.val_ref).

  (* A list related by a composed relation is related through an
     intermediate list. *)
  Lemma Forall2_Cross {T1 T2 T3} {R1 : T1 -> T2 -> Prop} {R2 : T2 -> T3 -> Prop} {xs zs} :
    Forall2 (Cross R1 R2) xs zs ->
    exists ys, Forall2 R1 xs ys /\ Forall2 R2 ys zs.
  Proof.
    intros H.
    induction H as [| x z xs zs [y [Hxy Hyz]] _ [ys [Hxys Hyzs]]].
    - exists []; split; constructor.
    - exists (y :: ys); split; constructor; assumption.
  Qed.

  Lemma V_val_ref {c v1 v2} :
    V c v1 v2 ->
    val_ref v1 v2.
  Proof.
    unfold V, val_ref, Cross.
    intros [v3 [HL [v4 [HC HR]]]].
    exists v3; split; [exact (L.V_val_ref HL) |].
    exists v4; split; [exact (C.V_val_ref _ _ _ HC) | exact (R.V_top_val_ref HR)].
  Qed.

End BehaviorRefinement.

Section Linking.

  (* Linking Preservation *)
  Lemma preserves_linking f w x e1 e2 e1' e2' :
    (w \in Exposed) ->
    f <> x ->
    ~ (f \in AS.occurs_free e1) ->
    ~ (f \in AS.occurs_free e2) ->
    trans_correct_top e1 e1' ->
    trans_correct_top e2 e2' ->
    trans_correct_top (AS.link f x e1 e2) (AT.link f w x e1' e2').
  Proof.
    unfold trans_correct_top, Cross.
    intros Hw Hfx Hf1 Hf2.
    intros HT1 HT2.
    destruct HT1 as [e3 [HL1 [e4 [HC1 HR1]]]].
    destruct HT2 as [e3' [HL2 [e4' [HC2 HR2]]]].

    pose proof (L.preserves_linking_top f x _ _ _ _ HL1 HL2) as HL.
    eexists; split; eauto.

    assert (Hf3 : ~ Ensembles.In var (AL.occurs_free e3) f) by (inv HL1; fcrush).
    assert (Hf3' : ~ Ensembles.In var (AL.occurs_free e3') f) by (inv HL2; fcrush).
    pose proof (C.preserves_linking f x e3 e3' e4 e4' Hfx Hf3 Hf3' HC1 HC2) as HC.
    eexists; split; [exact HC |].

    assert (Hf4 : ~ Ensembles.In var (R.Wa.occurs_free_top e4) f)
      by (intros Hin; apply Hf3; exact (C.trans_correct_top_subset _ _ HC1 f Hin)).
    assert (Hf4' : ~ Ensembles.In var (R.Wa.occurs_free_top e4') f)
      by (intros Hin; apply Hf3'; exact (C.trans_correct_top_subset _ _ HC2 f Hin)).
    eapply R.preserves_linking; eauto.
  Qed.

End Linking.

End Pipeline.

(* The pipeline for each analysis *)
Module SimpleAnnotatePipeline := Pipeline SimpleAnnotateComp.Annotate.
Module kCFAAnnotatePipeline := Pipeline kCFAAnnotateComp.Annotate.
