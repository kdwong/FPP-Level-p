import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryCompactAdjoints
import AlgebraicFPP.UnitaryCompactHighestLine
import AlgebraicFPP.CompactTangentObject

/-! The original positive form on the inducing compact type. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)
variable {τ σ : CompactType A} {r : Bool}
  {b : (Fin (p+q)) → (Fin (p+q)) → (Fin σ.dim → ℂ) →ₗ[ℂ] (Fin τ.dim → ℂ)}
open Representations TauCeti.Comodule WithConv
local notation "Res" => P.compactRestrictionFunctor
local notation:max "HomK" τ:arg X:arg => ((τ).tangentObject P ⟶ (Res).obj (X))

theorem tangent_isotypic {X : Representations.{0} P}
    (f : HomK τ X) (x : Vᶜ τ) : linearMap f x ∈ τ.isotypic X.coaction := by
  letI := τ.action
  letI := X.coaction
  unfold CompactType.isotypic
  apply le_iSup (fun g : Hom ℂ (ℂ ⊗[ℝ] A) (Vᶜ τ) X.V ↦ LinearMap.range g.toLinearMap)
    (τ.tangentHom P X f)
  exact ⟨x,rfl⟩

/-- Pull back the given positive form from a single compact type. -/
theorem positive_compact_copy (C : UnitaryMatrixCoordinates F)
    {X : Representations.{0} P} (H : X.InvariantHermitianForm F.conjugation)
    (ho : τ.Occurs X.coaction)
    (hp : ∀ x ∈ τ.isotypic X.coaction, x ≠ 0 → 0 < (H.toForm x x).re) :
    ∃ f : HomK τ X, f ≠ 0 ∧ ∃ G : PositiveForm (Vᶜ τ), C.CompactAdjoints τ G ∧
      ∀ x y, G.form x y = H.toForm (linearMap f x) (linearMap f y) := by
  letI := τ.action
  letI := X.coaction
  obtain ⟨u,hu⟩ := ho
  let f := (τ.tangentHom P X).symm u
  have he : linearMap f = u.toLinearMap :=
    (τ.tangentHom_linear P X f).symm.trans
      (congrArg Hom.toLinearMap ((τ.tangentHom P X).apply_symm_apply u))
  have hf : f ≠ 0 := fun h ↦ hu (he.symm.trans (by rw [h,linearMap_zero]))
  have hT (T : K) (v : Vᶜ τ) :
      linearMap f (typeLie τ T v) = X.action (P.inclusion T) (linearMap f v) := by
    rw [he,X.differential]
    exact (differential_natural T u v).symm
  refine ⟨f,hf,C.compact_adjoints H (linearMap f) hT ?_⟩
  intro v hv
  apply hp _ (tangent_isotypic f v)
  intro hz
  have hker (T : K) (y : Vᶜ τ) (hy : y ∈ LinearMap.ker (linearMap f)) :
      typeLie τ T y ∈ LinearMap.ker (linearMap f) := by
    apply LinearMap.mem_ker.mpr
    exact (hT T y).trans
      ((congrArg (X.action (P.inclusion T)) (LinearMap.mem_ker.mp hy)).trans (map_zero _))
  have h := C.compact_generates τ v hv (LinearMap.ker (linearMap f)) hz hker
  exact hu (he.symm.trans (LinearMap.ext fun y ↦ h y))

end UnitaryMatrixCoordinates

end ClassicalFPP
