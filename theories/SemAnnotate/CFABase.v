From Coq Require Import ZArith.ZArith Sets.Ensembles Lists.List.
From compcert.lib Require Export Maps.
From CertiCoq.LambdaANF Require Import Ensembles_util map_util set_util List_util tactics.
From CertiCoq.Libraries Require Import maps_util.
Import ListNotations.
Require Import Lia.
From Hammer Require Import Hammer Tactics Reflect.

From Common Require Import Util.
From SemAnnotate Require Import LabeledANF.

(* Definitions shared by the checking semantics of every CFA (0CFA in
   `SimpleCFA.v`, k-CFA in `kCFA.v`) and by the closure properties in
   `CFAProp.v`. *)

(* --------------------------------------------------------------- *)
(* The Unknown/Foreign Side                                          *)
(* --------------------------------------------------------------- *)

(* Everything the analysis does not see is summarised by two dedicated labels:
     - [l_top_intro]: *every* value that originates outside the analysed unit
     - [l_top_elim]: *every* elimination performed outside the analysed unit *)
Parameter l_top_intro l_top_elim : label.

(* Interaction Set *)
(* Each pair has the format (l_intro, l_elim). *)
Definition ainteraction : Type := (label * label).
Definition ainteractions := Ensemble ainteraction.

(* --------------------------------------------------------------- *)
(* Colors and Colored Interactions                                   *)
(* --------------------------------------------------------------- *)

(* Color *)
Definition color := nat.
Definition colors := Ensemble nat.

(* Colored Label *)
Definition clabel : Type := (color * label).
Definition clabels : Type := Ensemble clabel.

(* Interaction Set *)
(* Each pair has the format (l_intro, l_elim). *)
Definition interaction : Type := (clabel * clabel).
Definition interactions := Ensemble interaction.

(* --------------------------------------------------------------- *)
(* Approximation of Interactions                                     *)
(* --------------------------------------------------------------- *)

(* `approx_int c AI I`: the static interactions `AI` of the unit wearing color
   `c` over-approximate the collected interactions `I`, as seen from that unit.
   `l_top_intro` and `l_top_elim` approximate all foreign interactions:
   - an internal interaction is predicted as it is;
   - one of our values eliminated by the context is predicted as eliminated
     at `l_top_elim`;
   - a foreign value eliminated by us is predicted as introduced at
     `l_top_intro`;
   - interactions between other units are not constrained. *)
Definition approx_int (c : color) (AI : ainteractions) (I : interactions) : Prop :=
  forall c1 l1 c2 l2,
    (((c1, l1), (c2, l2)) \in I) ->
    (c1 = c -> c2 = c -> (l1, l2) \in AI) /\
    (c1 = c -> c2 <> c -> (l1, l_top_elim) \in AI) /\
    (c1 <> c -> c2 = c -> (l_top_intro, l2) \in AI).

Lemma approx_int_empty c AI :
  approx_int c AI (Empty_set _).
Proof. unfold approx_int, Ensembles.In. fcrush. Qed.

(* Adding an internal interaction of the unit `c` that its analysis predicts. *)
Lemma approx_int_add_internal {c AI l1 l2 I} :
  (l1, l2) \in AI ->
  approx_int c AI I ->
  approx_int c AI (((c, l1), (c, l2)) |: I).
Proof.
  unfold approx_int.
  intros Hl HI c1 l1' c2 l2' Hin.
  inv Hin.
  - match goal with [Hs : _ \in [set _] |- _] => inv Hs end.
    repeat split.
    + intros _ _; exact Hl.
    + intros _ Hneq; exfalso; apply Hneq; reflexivity.
    + intros Hneq _; exfalso; apply Hneq; reflexivity.
  - match goal with [HI' : _ \in I |- _] => exact (HI _ _ _ _ HI') end.
Qed.

Lemma approx_int_add {c AI cl I} :
  approx_int c AI [set cl] ->
  approx_int c AI I ->
  approx_int c AI (cl |: I).
Proof.
  unfold approx_int.
  intros H1 H2 c1 l1 c2 l2 Hin.
  inv Hin; eauto.
Qed.

Lemma approx_int_singleton {c AI c1 l1 c2 l2} :
  (c1 = c -> c2 = c -> (l1, l2) \in AI) ->
  (c1 = c -> c2 <> c -> (l1, l_top_elim) \in AI) ->
  (c1 <> c -> c2 = c -> (l_top_intro, l2) \in AI) ->
  approx_int c AI [set ((c1, l1), (c2, l2))].
Proof.
  unfold approx_int.
  intros H1 H2 H3 c1' l1' c2' l2' Hin.
  inv Hin.
  auto.
Qed.

Lemma approx_int_union {c AI I1 I2} :
  approx_int c AI I1 ->
  approx_int c AI I2 ->
  approx_int c AI (I1 :|: I2).
Proof.
  unfold approx_int.
  intros H1 H2 c1 l1 c2 l2 Hin.
  inv Hin; eauto.
Qed.
