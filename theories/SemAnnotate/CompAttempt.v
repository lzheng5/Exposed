From Coq Require Import ZArith.ZArith Sets.Ensembles Lists.List.
From compcert.lib Require Export Maps.
From CertiCoq.LambdaANF Require Import Ensembles_util map_util set_util List_util tactics.
From CertiCoq.Libraries Require Import maps_util.
Import ListNotations.
Require Import Lia.
From Hammer Require Import Hammer Tactics Reflect.

From Common Require Import Util RelComp.
From LambdaANF Require Import ANF.
From LambdaWeb Require Import ANF.
From SemAnnotate Require Comp SimpleAnnotateComp.

Module AS := LambdaANF.ANF.
Module AT := LambdaWeb.ANF.

(* Why the Annotate Functor Cannot Be Reused for the Semantic Pipeline

   Goal: get the top-level theorems of the Annotate functor (see
   `TrivialAnnotate/Annotate.v`) for free, by showing that the composed
   pipeline (see `Comp.v`)

     LambdaANF --Label--> LabeledANF --CFA--> .. --WebAssign--> .. --Rewrite--> LambdaWeb

   implies the top-level Annotate relation.

   At the top level only exposed values cross the boundary, and on exposed
   values the Annotate relation does not depend on the analysis (see
   `AnnotateVVTop.exposed_V_relate`).  So the question boils down to the
   *equivalence* of the composed V relation and the Annotate V relation on
   exposed values ([V_V_top] below).

   They are not equivalent: the composed relation is more concrete.  It
   makes every intermediate value explicit and requires them to satisfy the
   invariants of each stage, whereas the Annotate relation only relates the
   two ends.  Going from the Annotate relation to the composed one means
   recovering information the Annotate relation does not have.

   We use the 0CFA pipeline (`SimpleAnnotatePipeline`) for illustration. *)

(* ------------------------------------------------------------------ *)
(* The Top-level Annotate Relation                                    *)
(* ------------------------------------------------------------------ *)

(* The unpacked `AnnotateTop` relation of `TrivialAnnotate/Annotate.v`, where
   every value is exposed. *)

Definition R' (P : nat -> AS.val -> AT.wval -> Prop) (i : nat) (r1 : AS.res) (r2 : AT.res) :=
  match r1, r2 with
  | AS.OOT, AT.OOT => True
  | AS.Res v1, AT.Res v2 => P i v1 v2
  | _, _ => False
  end.

Definition E' (P : nat -> AS.val -> AT.wval -> Prop) (ex : bool) (i : nat) (ρ1 : AS.env) (e1 : AS.exp) (ρ2 : AT.env) (e2 : AT.exp) : Prop :=
  forall j1 r1,
    j1 <= i ->
    AS.bstep_fuel ρ1 e1 j1 r1 ->
    exists j2 r2,
      AT.bstep_fuel ex ρ2 e2 j2 r2 /\
        R' P (i - j1) r1 r2.

Fixpoint V_top (i : nat) (v1 : AS.val) (wv2 : AT.wval) {struct i} : Prop :=
  wf_val wv2 /\
    exposed wv2 /\
    match wv2 with
    | AT.TAG _ w2 v2 =>
        (* note: any exposed web [w2] is accepted *)
        match v1, v2 with
        | AS.Vconstr c1 vs1, AT.Vconstr c2 vs2 =>
            c1 = c2 /\
              match i with
              | 0 => length vs1 = length vs2
              | S i0 => Forall2 (V_top i0) vs1 vs2
              end

        | AS.Vfun f1 ρ1 xs1 e1, AT.Vfun f2 ρ2 xs2 e2 =>
            length xs1 = length xs2 /\
              match i with
              | 0 => True
              | S i0 =>
                  (* note: only the behavior of the two bodies is related *)
                  forall j vs1 vs2 ρ3 ρ4,
                    j <= i0 ->
                    Forall exposed vs2 ->
                    Forall2 (V_top (i0 - (i0 - j))) vs1 vs2 ->
                    set_lists xs1 vs1 (M.set f1 (AS.Vfun f1 ρ1 xs1 e1) ρ1) = Some ρ3 ->
                    set_lists xs2 vs2 (M.set f2 (Tag w2 (AT.Vfun f2 ρ2 xs2 e2)) ρ2) = Some ρ4 ->
                    E' V_top true (i0 - (i0 - j)) ρ3 e1 ρ4 e2
              end

        | _, _ => False
        end
    end.

Definition R_top := (R' V_top).

Definition E_top := (E' V_top).

Definition G_top i Γ1 ρ1 ρ2 :=
  wf_env ρ2 /\
    forall x,
      (x \in Γ1) ->
      exists v1 v2,
        M.get x ρ1 = Some v1 /\
          M.get x ρ2 = Some v2 /\
          V_top i v1 v2.

Definition trans_correct_top etop etop' :=
  AT.occurs_free etop' \subset AS.occurs_free etop /\
    forall i ρ1 ρ2,
      G_top i (AS.occurs_free etop) ρ1 ρ2 ->
      E_top true i ρ1 etop ρ2 etop'.

(* ------------------------------------------------------------------ *)
(* The Composed Relation                                              *)
(* ------------------------------------------------------------------ *)

Module P := SemAnnotate.Comp.SimpleAnnotatePipeline.

(* [P.V c v1 v2] unfolds to: there are intermediate values [vL] (labeled),
   [vA] (analysis-colored), and [vW] (web-colored) such that

     forall k, Label.V k v1 vL
     forall k, SimpleCFA.V_top θ k vL vA
     forall k, SimpleWebAssign.V_top θ ω k vA vW
     forall k, Rewrite.V_top k vW v2

   where [c = (θ, ω)]. *)

(* ------------------------------------------------------------------ *)
(* The Equivalence Fails                                              *)
(* ------------------------------------------------------------------ *)

(* Note the composed relation is not step-indexed (every stage is
   [forall k]), so we compare it with [forall i, V_top i]. *)
Lemma V_V_top :
  forall c v1 v2,
    exposed v2 ->
    (P.V c v1 v2 <-> forall i, V_top i v1 v2).
Proof.
  intros c v1 v2 Hex.
  split; intros HV.
  - (* (->) composed => Annotate.

       Fine for constructors.  But for closures, [V_top] hands us arguments
       related by [V_top] only, whereas the composed closure relation needs
       arguments related by the composed relation.  By contravariance, this
       direction already needs the other direction (<-). *)
    admit.
  - (* (<-) Annotate => composed.

       Given [v1 = Vfun f ρ1 xs e1] and [v2 = Tag w (Vfun f ρ2 xs e2)], where
       [e2] is arbitrary code only known to behave like [e1], we have to
       invent [vL], [vA], [vW]:

       1. The analysis and web assignment stages relate closures with the
          *same* body ([e1 = e2] in `SimpleCFA.V` and `SimpleWebAssign.V`),
          so the bodies of [vL], [vA], [vW] are all one labeled body [eL].
          The closure must moreover be recorded in the analysis result of
          its unit, with the web map covering its labels.

       2. Rewrite then relates [vW] to [v2] semantically, i.e., it needs
          [eL ⊑ e2].  But [V_top] only gives [e1 ⊑ e2], and Label only gives
          [e1 ⊑ eL].  Getting [eL ⊑ e2] would need the reverse [eL ⊑ e1],
          which none of the stages provides.

       3. The web assignment fixes the web of an exposed closure by its arity
          ([w = w_fun_ext (length xs)], see `SimpleWebAssign.V`), and Rewrite
          requires [w] to be the web of the closure's label.  [V_top] accepts
          any exposed [w].  So unless `Exposed` is a singleton, this
          direction is plainly false.

       That is, [V_top] does not carry enough information to reconstruct
       the intermediate values. *)
    admit.
Abort.

(* Consequently, the composed top-level relation cannot be turned into the
   Annotate one.  The environments related by [G_top] are exactly where we
   would need (<-): to use the pipeline we have to build the intermediate
   environments on the spot, but we cannot.  (On top of that, [G_top] only
   holds at a single index [i], whereas each stage asks for [forall k].) *)
Lemma trans_correct_trans_correct_top e1 e2 :
  P.trans_correct_top e1 e2 ->
  trans_correct_top e1 e2.
Proof.
  intros HT.
  split; [eapply P.trans_correct_top_subset; eauto |].
  intros i ρ1 ρ2 HG.
  (* need [P.G c (AS.occurs_free e1) ρ1 ρ2] from [G_top i ...ρ1 ρ2]: stuck. *)
Abort.

(* ------------------------------------------------------------------ *)
(* Detailed Discussion: Non-transitivity of Cross-language Logical Relations   *)
(* ------------------------------------------------------------------ *)

(* The failure above is an instance of a well-known problem: cross-language
   logical relations do not compose into a direct relation ("vertical
   compositionality").

   1. Where it breaks.

      Take S -> T -> U with relations [~ST], [~TU], and a direct [~SU] of the
      same shape.  The function case of each is contravariant:

        f_s ~ f_u  :=  forall a_s a_u, a_s ~ a_u -> f_s a_s ~E f_u a_u

      To show [~ST ; ~TU ⊆ ~SU] at function types, we are given arguments
      [a_s ~SU a_u] and must find a middle [a_t] with [a_s ~ST a_t] and
      [a_t ~TU a_u], i.e., we need the reverse inclusion [~SU ⊆ ~ST ; ~TU] at
      the argument types.  So both directions are needed at once (this is
      the [(->)] / [(<-)] dependency in [V_V_top]).

      The reverse inclusion asks to back-translate arbitrary target code
      [a_u] into the middle language, which fails when
      - the middle language cannot express it (here: the CFA and web
        assignment stages require the body to be the labeled source body);
      - the middle relations require invariants [a_u] cannot provide (here:
        analysis facts, label webs, [w = w_fun_ext (length xs)]);
      - the relations are one-directional (here: we would need [eL ⊑ e1],
        but only [e1 ⊑ eL] is proven).

   2. Step-indexing makes it worse.

      Even within a single language, step-indexed logical relations are not
      known to be transitive directly; transitivity is usually obtained by a
      detour through contextual approximation (soundness and completeness).
      Across languages there is no such notion to go through.  Also, a pair
      related at index [i] says nothing beyond [i] steps, while each stage of
      the pipeline asks for [forall k].

   3. Known ways around it.

      - Take the composition as the specification.  This is what CompCertO
        (Koenig & Shao, PLDI 2021) does with simulation conventions, and what
        `Comp.v` does here.

      - Simplify the composition by interpolation: construct the middle object
        from the two ends.  Later CompCert work does this for memory
        injections, which works because the middle languages share a memory
        model.  Here the middle closure would need an analysis result and a
        web map, which only a valid analysis of its body justifies.

      - Design transitive relations, e.g., the parametric inter-language
        simulations of Pilsner (Neis et al., ICFP 2015), at the cost of
        considerably more machinery.

      - Use a multi-language semantics (Perconti & Ahmed, ESOP 2014), where
        every middle language can embed foreign values through boundaries.
        Here that would mean adding a "foreign closure" to each intermediate
        language, related by [V_top] and analyzed as unknown.

      Patterson & Ahmed ("The Next 700 Compiler Correctness Theorems", ICFP 2019) compare these approaches. 
      They point out that a cross-language logical relation gives separate compilation easily, 
      but vertical compositionality is not automatic. 
      You either compose relations, as in CompCertO and your Comp.v, or pay for transitivity, 
      as with Pilsner or multi-language semantics.

   4. Takeaway.

      The composed relation keeps the intermediate states, whereas [V_top]
      forgets them; recovering them is exactly the missing interpolation step.
      
      So we keep the composed relation of `Comp.v` as the top-level
      specification rather than reusing the Annotate functor. *)