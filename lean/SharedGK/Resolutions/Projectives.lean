import SharedGK.Modules.Basic
import SharedGK.LieInduction.Lie
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraSubquotients
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-! Induction from the image of the compact Lie algebra gives projective presentations. -/

noncomputable section
open Langlands.RealCoveringGroups CategoryTheory
open scoped TensorProduct

namespace Langlands.HarishChandra.GK
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g] {H : HarishChandraPair K g}

/-- A compact intertwiner commutes with all the differentiated operators. -/
theorem intertwines_differential {X Y : GK.{0} H} (f : X.V →ₗ[ℂ] Y.V)
    (hf : ∀ k x, f (X.compactAction k x) = Y.compactAction k (f x))
    (D : H.group.Lie) (v : X.V) :
    f (X.lieAction (H.embedding D) v) = Y.lieAction (H.embedding D) (f v) := by
  let _ := X.coaction
  let _ := Y.coaction
  let a : TauCeti.Comodule.Hom ℂ H.group.Coord X.V Y.V :=
    ⟨f, (colinear (X := X) (Y := Y) f).mpr hf⟩
  have e := (ClassicalFPP.RationalComodule.differential_natural D a v).symm
  exact (congrArg f (LinearMap.congr_fun (X.coaction_equations.1 D) v)).trans
    (e.trans (LinearMap.congr_fun (Y.coaction_equations.1 D) (f v)).symm)

/-- For a pair in which the group accounts for the entire Lie algebra,
complete reducibility gives the lifting property for every object. -/
theorem projective_of_surjective_embedding (h : Function.Surjective H.embedding)
    (X : GK.{0} H) : Projective X := by
  constructor
  intro Y Z f p hp
  let q : Y.compactAction.IntertwiningMap Z.compactAction :=
    ⟨linear p, fun k ↦ LinearMap.ext (group p k)⟩
  let a : X.compactAction.IntertwiningMap Z.compactAction :=
    ⟨linear f, fun k ↦ LinearMap.ext (group f k)⟩
  obtain ⟨l, hl⟩ := exists_intertwining_lift_of_semisimple
    (Y.isGK.1.semisimple H.reductive) q (surjective p) a
  have hk : ∀ k x, l.toLinearMap (X.compactAction k x) = Y.compactAction k (l.toLinearMap x) :=
    fun k ↦ LinearMap.congr_fun (l.isIntertwining' k)
  refine ⟨ofLinear l.toLinearMap hk ?_, hom_ext (LinearMap.ext hl)⟩
  intro x v
  obtain ⟨D, rfl⟩ := h x
  exact intertwines_differential (X := X) (Y := Y) l.toLinearMap hk D v

variable (H)

/-- The image of the compact Lie algebra is an invariant Lie subalgebra. -/
theorem compactSubalgebra : H.Stable H.embedding.range where
  contains Y := ⟨Y, rfl⟩
  invariant k := by
    rintro _ ⟨Y, rfl⟩
    obtain ⟨Z, _, e⟩ := H.equivariant k Y
    exact ⟨Z, e⟩

theorem compactEmbeddingSurjective :
    Function.Surjective (compactSubalgebra H).pair.embedding := by
  rintro ⟨x, Y, hY⟩
  exact ⟨Y, Subtype.ext hY⟩

/-- Projective presentation by induction of the restricted module. The
counit is surjective because it is split after restriction. -/
def inducedPresentation (X : GK.{0} H) : ProjectivePresentation X := by
  let h := compactSubalgebra H
  let A := h.inductionAdjunction
  let _ := h.coinductionAdjunction.isLeftAdjoint
  refine { p := h.induce.obj (h.restrict.obj X)
           projective := A.map_projective _ (projective_of_surjective_embedding
             (compactEmbeddingSurjective H) _)
           f := A.counit.app X
           epi := ?_ }
  constructor
  intro Y f g e
  have eq := congrArg (fun j ↦ A.homEquiv (h.restrict.obj X) Y j) e
  rw [A.homEquiv_naturality_right, A.homEquiv_naturality_right,
    A.homEquiv_unit, A.right_triangle_components, Category.id_comp, Category.id_comp] at eq
  exact hom_ext (congrArg (fun j : h.restrict.obj X ⟶ h.restrict.obj Y ↦ linear j) eq)

instance instEnoughProjectives : EnoughProjectives (GK.{0} H) where
  presentation X := ⟨inducedPresentation H X⟩

variable {H}

def projectiveResolution (X : GK.{0} H) : ProjectiveResolution X :=
  ProjectiveResolution.of X

end Langlands.HarishChandra.GK
